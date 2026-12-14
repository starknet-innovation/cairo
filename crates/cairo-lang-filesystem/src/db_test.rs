use cairo_lang_test_utils::test;
use cairo_lang_utils::Intern;

use super::FilesGroup;
use crate::cfg::{Cfg, CfgSet};
use crate::db::CrateConfiguration;
use crate::flag::{Flag, FlagsGroup};
use crate::ids::{CrateLongId, Directory, FlagId, FlagLongId, SmolStrId};
use crate::test_utils::FilesDatabaseForTesting;
use crate::{override_file_content, set_crate_config};

#[test]
fn test_filesystem() {
    let mut db = FilesDatabaseForTesting::default();

    let directory = Directory::Real("src".into());
    let child_str = "child.cairo";
    let db_ref = &mut db;
    let file_id = directory.file(db_ref, child_str);
    override_file_content!(db_ref, file_id, Some("content\n".into()));

    let config = CrateConfiguration::default_for_root(directory.clone());
    let crt = CrateLongId::plain(SmolStrId::from(db_ref, "my_crate")).intern(db_ref);
    set_crate_config!(db_ref, crt, Some(config.clone()));

    let crt = CrateLongId::plain(SmolStrId::from(&db, "my_crate")).intern(&db);
    let crt2 = CrateLongId::plain(SmolStrId::from(&db, "my_crate2")).intern(&db);

    assert_eq!(db.crate_config(crt), Some(&config));
    assert!(db.crate_config(crt2).is_none());

    let file_id = directory.file(&db, child_str);
    assert_eq!(db.file_content(file_id).unwrap(), "content\n");
}

#[test]
fn test_flags() {
    let mut db = FilesDatabaseForTesting::default();

    let add_withdraw_gas_flag_id = FlagLongId(Flag::ADD_WITHDRAW_GAS.into());
    db.set_flag(add_withdraw_gas_flag_id.clone(), Some(Flag::AddWithdrawGas(false)));
    let id = add_withdraw_gas_flag_id.intern(&db);

    assert_eq!(db.get_flag(id), Some(Flag::AddWithdrawGas(false)));
    assert!(db.get_flag(FlagId::new(&db, FlagLongId("non_existing_flag".into()))).is_none());
}

#[test]
fn test_cfgs() {
    let mut db = FilesDatabaseForTesting::default();

    db.use_cfg(&CfgSet::from_iter([Cfg::name("test"), Cfg::kv("k", "v1")]));

    db.use_cfg(&CfgSet::from_iter([Cfg::kv("k", "v2")]));

    assert_eq!(
        db.cfg_set(),
        &CfgSet::from_iter([Cfg::name("test"), Cfg::kv("k", "v1"), Cfg::kv("k", "v2")])
    )
}

#[test]
fn document_edits_and_bulk_migration() {
    use salsa::Setter;

    use super::{files_group_input, set_file_override};
    use crate::ids::FileInput;

    let mut db = FilesDatabaseForTesting::default();
    let group = files_group_input(&db);
    let dir = Directory::Real("missing".into());
    let a = FileInput::OnDisk("missing/a.cairo".into());
    let b = FileInput::OnDisk("missing/b.cairo".into());
    let read =
        |db: &FilesDatabaseForTesting, path| db.file_content(dir.file(db, path)).map(str::to_owned);
    assert_eq!(read(&db, "a.cairo"), None);
    set_file_override(&mut db, a.clone(), Some("a".into()));
    set_file_override(&mut db, b.clone(), Some("b".into()));
    let before = group.file_overrides(&db).clone();
    assert_eq!(db.file_overrides().len(), 2);
    set_file_override(&mut db, a.clone(), Some("changed".into()));
    assert_eq!(read(&db, "a.cairo").as_deref(), Some("changed"));
    assert_eq!(read(&db, "b.cairo").as_deref(), Some("b"));
    assert_eq!(db.file_overrides()[&dir.file(&db, "a.cairo")].as_ref(), "changed");
    let replaced = group.set_file_overrides(&mut db).to(before).unwrap();
    assert_eq!(&*replaced[&a], "changed");
    assert_eq!(read(&db, "a.cairo").as_deref(), Some("a"));
    set_file_override(&mut db, a.clone(), None);
    assert_eq!(read(&db, "a.cairo"), None);
    assert_eq!(read(&db, "b.cairo").as_deref(), Some("b"));
    set_file_override(&mut db, a, Some("reopened".into()));
    assert_eq!(read(&db, "a.cairo").as_deref(), Some("reopened"));
    group.set_file_overrides(&mut db).to(Some(Default::default()));
    assert!(db.file_overrides().is_empty());
    assert_eq!(read(&db, "a.cairo"), None);
    assert_eq!(read(&db, "b.cairo"), None);
}

#[test]
fn closing_override_observes_current_disk_contents() {
    use std::fs;

    use crate::db::set_file_override;
    use crate::ids::{FileInput, FileLongId};

    let path = std::env::temp_dir().join(format!("cairo-override-{}.cairo", std::process::id()));
    fs::File::create_new(&path).unwrap();
    let mut db = FilesDatabaseForTesting::default();
    let file = FileInput::OnDisk(path.clone());
    let read = |db: &FilesDatabaseForTesting| {
        let id = FileLongId::OnDisk(path.clone()).intern(db);
        db.file_content(id).unwrap().to_string()
    };
    assert_eq!(read(&db), "");
    set_file_override(&mut db, file.clone(), Some("buffer".into()));
    fs::write(&path, "changed outside editor").unwrap();
    assert_eq!(read(&db), "buffer");
    set_file_override(&mut db, file, None);
    assert_eq!(read(&db), "changed outside editor");
    fs::remove_file(path).unwrap();
}

#[test]
fn stable_snapshot_demotion_and_replacement() {
    use salsa::{Durability, Setter};

    use super::{files_group_input, set_file_override};
    use crate::ids::FileInput;

    let mut db = FilesDatabaseForTesting::default();
    let group = files_group_input(&db);
    let dir = Directory::Real("missing".into());
    let dependency = FileInput::OnDisk("missing/lib.cairo".into());
    let active = FileInput::OnDisk("missing/main.cairo".into());
    let stable = |value: &str| {
        Some(
            [(dependency.clone(), value.into()), (active.clone(), "v1".into())]
                .into_iter()
                .collect(),
        )
    };
    group.set_file_overrides(&mut db).with_durability(Durability::MEDIUM).to(stable("lib1"));
    let read =
        |db: &FilesDatabaseForTesting, path| db.file_content(dir.file(db, path)).map(str::to_owned);
    assert_eq!(read(&db, "lib.cairo").as_deref(), Some("lib1"));
    for version in ["v2", "v3"] {
        set_file_override(&mut db, active.clone(), Some(version.into()));
        assert_eq!(read(&db, "main.cairo").as_deref(), Some(version));
        assert_eq!(read(&db, "lib.cairo").as_deref(), Some("lib1"));
    }
    set_file_override(&mut db, dependency.clone(), Some("lib2".into()));
    assert_eq!(read(&db, "lib.cairo").as_deref(), Some("lib2"));
    group.set_file_overrides(&mut db).with_durability(Durability::MEDIUM).to(stable("lib3"));
    assert_eq!(read(&db, "lib.cairo").as_deref(), Some("lib3"));
    assert_eq!(read(&db, "main.cairo").as_deref(), Some("v1"));
    set_file_override(&mut db, dependency, None);
    assert_eq!(read(&db, "lib.cairo"), None);
}

#[test]
fn snapshot_refresh_checks_text_order_and_membership() {
    use super::files_group_input;
    use crate::ids::FileInput;

    let mut db = FilesDatabaseForTesting::default();
    let group = files_group_input(&db);
    let a = FileInput::OnDisk("absent/a.cairo".into());
    let b = FileInput::OnDisk("absent/b.cairo".into());
    let snapshot = |v: &str| [(a.clone(), v.into()), (b.clone(), "b".into())].into_iter().collect();
    let dir = Directory::Real("absent".into());
    let read =
        |db: &FilesDatabaseForTesting, path| db.file_content(dir.file(db, path)).map(str::to_owned);
    group.refresh_file_overrides(&mut db, snapshot("aa"));
    let handles = group.override_slots(&db).clone();
    assert_eq!(read(&db, "a.cairo").as_deref(), Some("aa"));
    assert_eq!(read(&db, "b.cairo").as_deref(), Some("b"));
    for value in ["ab", "ab", "ba", "aa"] {
        group.refresh_file_overrides(&mut db, snapshot(value));
        assert!(group.override_slots(&db) == &handles);
        assert_eq!(read(&db, "a.cairo").as_deref(), Some(value));
        assert_eq!(read(&db, "b.cairo").as_deref(), Some("b"));
        assert_eq!(group.file_overrides(&db).as_ref().unwrap()[&a].as_ref(), value);
    }
    group.refresh_file_overrides(
        &mut db,
        [(b.clone(), "c".into()), (a.clone(), "ab".into())].into_iter().collect(),
    );
    assert_eq!(group.file_overrides(&db).as_ref().unwrap().keys().next(), Some(&b));
    group.refresh_file_overrides(&mut db, [(b, "d".into())].into_iter().collect());
    assert_eq!(read(&db, "a.cairo"), None);
    assert_eq!(read(&db, "b.cairo").as_deref(), Some("d"));
}

#[test]
fn identical_snapshot_still_validates_disk_dependencies() {
    use super::files_group_input;
    use crate::ids::{FileInput, FileLongId};

    let mut db = FilesDatabaseForTesting::default();
    let group = files_group_input(&db);
    let path = std::env::temp_dir().join(format!("cairo-refresh-{}.cairo", std::process::id()));
    std::fs::File::create_new(&path).unwrap();
    let file = || FileLongId::OnDisk(path.clone());
    let buffers =
        || [(FileInput::OnDisk("buffer.cairo".into()), "v1".into())].into_iter().collect();
    group.refresh_file_overrides(&mut db, buffers());
    assert_eq!(db.file_content(file().intern(&db)), Some(""));
    std::fs::write(&path, "disk").unwrap();
    group.refresh_file_overrides(&mut db, buffers());
    assert_eq!(db.file_content(file().intern(&db)), Some("disk"));
    std::fs::remove_file(&path).unwrap();
    group.refresh_file_overrides(&mut db, buffers());
    assert_eq!(db.file_content(file().intern(&db)), None);
}

#[test]
fn refresh_reuses_exact_keys_and_releases_closed_buffers() {
    use super::files_group_input;
    use crate::ids::FileInput;

    let mut db = FilesDatabaseForTesting::default();
    let group = files_group_input(&db);
    let dir = Directory::Real("absent".into());
    let files = ["a.cairo", "b.cairo", "c.cairo", "d.cairo"];
    let input = |i: usize| FileInput::OnDisk(std::path::Path::new("absent").join(files[i]));
    // Include simultaneous membership, order and equal-length content changes,
    // a complete close, and reopening the same key with a fresh handle.
    for keys in [&[0, 1, 2][..], &[2, 0, 1], &[3, 1, 2], &[0, 3], &[], &[2, 3, 1, 0], &[0, 1, 2, 3]]
    {
        let prior = group.override_slots(&db).clone().unwrap_or_default();
        let snapshot: super::OverrideMap = keys
            .iter()
            .enumerate()
            .map(|(index, &id)| (input(id), format!("{index}").into()))
            .collect();
        group.refresh_file_overrides(&mut db, snapshot.clone());
        assert_eq!(group.file_overrides(&db), &Some(snapshot.clone()));
        let next = group.override_slots(&db).as_ref().unwrap();
        for (key, handle) in prior {
            if let Some(slot) = next.get(&key) {
                assert!(handle == *slot);
            } else {
                assert!(handle.text(&db).is_empty());
            }
        }
        for (i, &name) in files.iter().enumerate() {
            assert_eq!(
                db.file_content(dir.file(&db, name)),
                snapshot.get(&input(i)).map(AsRef::as_ref)
            );
        }
    }
}

#[test]
fn managed_index_tracks_the_authoritative_view_across_all_writers() {
    use salsa::{Durability, Setter};

    use super::{OverrideMap, files_group_input, set_file_override};
    use crate::ids::{FileInput, FileKind, VirtualFileInput};

    let mut db = FilesDatabaseForTesting::default();
    let group = files_group_input(&db);
    let names = [
        FileInput::OnDisk("absent/x.cairo".into()),
        FileInput::OnDisk("absent/y.cairo".into()),
        FileInput::OnDisk("absent/z.cairo".into()),
        FileInput::Virtual(VirtualFileInput {
            parent: None,
            name: "inline".into(),
            content: "raw".into(),
            code_mappings: Default::default(),
            kind: FileKind::Module,
            original_item_removed: false,
        }),
    ];
    let mut current = OverrideMap::default();
    // First pin the two-file base. The third file is deliberately outside it.
    for (i, key) in names[..2].iter().enumerate() {
        current.insert(key.clone(), format!("s{i}").into());
    }
    group.refresh_file_overrides(&mut db, current.clone());
    let stable = group.base_slots(&db).clone();
    current.insert(names[2].clone(), "third".into());
    group.refresh_file_overrides(&mut db, current.clone());
    assert!(group.base_slots(&db) == &stable);
    let mut state = 17_u32;
    for step in 0..1024 {
        state = state.wrapping_mul(1664525).wrapping_add(1013904223);
        let index = (state >> 30) as usize;
        let key = names[index].clone();
        let text =
            (state & 0x100 != 0).then(|| std::sync::Arc::<str>::from(format!("v{}", step % 10)));
        if let Some(v) = &text {
            current.insert(key.clone(), v.clone());
        } else {
            current.swap_remove(&key);
        }
        match (state >> 8) % 13 {
            0 => {
                group
                    .set_file_overrides(&mut db)
                    .with_durability(Durability::MEDIUM)
                    .to(Some(current.clone()));
            }
            1 => {
                group.set_file_overrides(&mut db).to(Some(current.clone()));
            }
            2 | 3 => set_file_override(&mut db, key, text),
            4 => {
                group.set_file_overrides(&mut db).to(None);
                assert!(group.file_overrides(&db).is_none() && group.base_slots(&db).is_none());
                group.refresh_file_overrides(&mut db, current.clone());
            }
            _ => {
                if state & 0x4000 != 0 {
                    current = current.into_iter().rev().collect();
                }
                group.refresh_file_overrides(&mut db, current.clone());
            }
        }
        let handles = group.override_slots(&db).as_ref().unwrap();
        if let Some(base) = group.base_slots(&db).as_ref() {
            assert!(base.iter().all(|(k, v)| handles.get(k) == Some(v)));
            assert!(base.get(&names[3]) == handles.get(&names[3]));
        }
        let view = group.file_overrides(&db).as_ref().unwrap();
        assert!(current.iter().eq(view.iter()));
        assert_eq!(db.file_overrides().len(), current.len());
        for (i, name) in names.iter().enumerate() {
            let file = name.clone().into_file_long_id(&db).intern(&db);
            let fallback = (i == 3).then_some("raw");
            let expected = current.get(name).map(AsRef::as_ref);
            assert_eq!(db.file_content(file), expected.or(fallback), "step {step}, key {i}");
            assert_eq!(db.file_overrides().get(&file).map(|s| s.as_ref()), expected);
        }
    }
}

#[test]
fn default_bulk_updates_keep_identity_and_return_the_original_order() {
    use salsa::{Durability, Setter};

    use super::{OverrideMap, files_group_input};
    use crate::ids::FileInput;

    let mut db = FilesDatabaseForTesting::default();
    let group = files_group_input(&db);
    let a = FileInput::OnDisk("a.cairo".into());
    let b = FileInput::OnDisk("b.cairo".into());
    let one: OverrideMap = [(a.clone(), "a".into()), (b.clone(), "b".into())].into_iter().collect();
    let two: OverrideMap = [(b.clone(), "b".into()), (a.clone(), "c".into())].into_iter().collect();
    let set = |db: &mut FilesDatabaseForTesting, values: &OverrideMap| {
        group.set_file_overrides(db).to(Some(values.clone()))
    };
    assert!(set(&mut db, &one).unwrap().is_empty());
    let slots = group.override_slots(&db).clone().unwrap();
    assert!(set(&mut db, &two).unwrap().iter().eq(one.iter()));
    assert!(group.file_overrides(&db).as_ref().unwrap().iter().eq(two.iter()));
    for key in [&a, &b] {
        assert!(group.override_slots(&db).as_ref().unwrap()[key] == slots[key]);
    }
    assert!(set(&mut db, &two).unwrap().iter().eq(two.iter()));
    let old = group
        .set_file_overrides(&mut db)
        .with_durability(Durability::MEDIUM)
        .to(Some(one.clone()))
        .unwrap();
    assert!(old.iter().eq(two.iter()));
    for key in [&a, &b] {
        assert!(group.override_slots(&db).as_ref().unwrap()[key] != slots[key]);
        assert!(slots[key].text(&db).is_empty());
    }
    assert!(group.set_file_overrides(&mut db).to(None).unwrap().iter().eq(one.iter()));
    assert!(group.file_overrides(&db).is_none());
    assert!(set(&mut db, &two).is_none());
    assert!(group.file_overrides(&db).as_ref().unwrap().iter().eq(two.iter()));
}

#[test]
fn both_user_and_core_sources_remain_editable() {
    use salsa::Setter;

    use super::{OverrideMap, files_group_input, init_dev_corelib};
    use crate::ids::FileInput;

    let mut db = FilesDatabaseForTesting::default();
    init_dev_corelib(&mut db, "lib/core".into());
    let group = files_group_input(&db);
    let core = FileInput::OnDisk("lib/core/lib.cairo".into());
    let local = FileInput::OnDisk("lib/core_app/lib.cairo".into());
    let mut snapshot: OverrideMap =
        [(core.clone(), "core".into()), (local.clone(), "app".into())].into_iter().collect();
    for (key, text) in [(&local, "app"), (&local, "changed"), (&core, "new"), (&local, "undo")] {
        snapshot.insert(key.clone(), text.into());
        group.set_file_overrides(&mut db).to(Some(snapshot.clone()));
        for (name, want) in snapshot.iter() {
            let id = name.clone().into_file_long_id(&db).intern(&db);
            assert_eq!(db.file_content(id), Some(want.as_ref()));
        }
    }
}
