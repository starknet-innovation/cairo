use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::sync::Arc;

use cairo_lang_utils::Intern;
use cairo_lang_utils::ordered_hash_map::OrderedHashMap;
use salsa::{Database, Setter};
use semver::Version;
use serde::{Deserialize, Serialize};
use smol_str::SmolStr;

use crate::cfg::CfgSet;
use crate::flag::Flag;
use crate::ids::{
    ArcStr, BlobId, BlobLongId, CodeMapping, CodeOrigin, CrateId, CrateInput, CrateLongId,
    Directory, DirectoryInput, FileId, FileInput, FileLongId, FlagLongId, SmolStrId, SpanInFile,
    Tracked, VirtualFile,
};
use crate::span::{FileSummary, TextOffset, TextSpan, TextWidth};

#[cfg(test)]
#[path = "db_test.rs"]
mod test;

pub const CORELIB_CRATE_NAME: &str = "core";
pub const CORELIB_VERSION: &str = env!("CARGO_PKG_VERSION");

/// Unique identifier of a crate.
///
/// This directly translates to [DependencySettings::discriminator] except the discriminator
/// **must** be `None` for the core crate.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize, Hash)]
pub struct CrateIdentifier(String);

impl<T: ToString> From<T> for CrateIdentifier {
    fn from(value: T) -> Self {
        Self(value.to_string())
    }
}

impl From<CrateIdentifier> for String {
    fn from(value: CrateIdentifier) -> Self {
        value.0
    }
}

/// Same as `CrateConfiguration` but without interning the root directory.
/// This is used to avoid the need to intern the file id inside salsa database inputs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CrateConfigurationInput {
    pub root: DirectoryInput,
    pub settings: CrateSettings,
    pub cache_file: Option<BlobLongId>,
}

impl CrateConfigurationInput {
    /// Converts the input into an [`CrateConfiguration`].
    pub fn into_crate_configuration(self, db: &dyn Database) -> CrateConfiguration<'_> {
        CrateConfiguration {
            root: self.root.into_directory(db),
            settings: self.settings,
            cache_file: self.cache_file.map(|blob_long_id| blob_long_id.intern(db)),
        }
    }
}

/// A configuration per crate.
#[derive(Clone, Debug, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub struct CrateConfiguration<'db> {
    /// The root directory of the crate.
    pub root: Directory<'db>,
    pub settings: CrateSettings,
    pub cache_file: Option<BlobId<'db>>,
}
impl<'db> CrateConfiguration<'db> {
    /// Returns a new configuration.
    pub fn default_for_root(root: Directory<'db>) -> Self {
        Self { root, settings: CrateSettings::default(), cache_file: None }
    }

    /// Converts the configuration into an [`CrateConfigurationInput`].
    pub fn into_crate_configuration_input(self, db: &dyn Database) -> CrateConfigurationInput {
        CrateConfigurationInput {
            root: self.root.into_directory_input(db),
            settings: self.settings,
            cache_file: self.cache_file.map(|blob_id| blob_id.long(db).clone()),
        }
    }
}

/// Same as `CrateConfiguration` but without the root directory.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct CrateSettings {
    /// The name reflecting how the crate is referred to in the Cairo code e.g. `use crate_name::`.
    /// If set to [`None`] then [`CrateIdentifier`] key will be used as a name.
    pub name: Option<String>,
    /// The crate's Cairo edition.
    pub edition: Edition,
    /// The crate's version.
    ///
    /// ## [CrateSettings::version] vs. [DependencySettings::discriminator]
    ///
    /// Cairo uses semantic versioning for crates.
    /// The version field is an optional piece of metadata that can be attached to a crate
    /// and is used in various lints and can be used as a context in diagnostics.
    ///
    /// On the other hand, the discriminator is a unique identifier that allows including multiple
    /// copies of a crate in a single compilation unit.
    /// It is free-form and never reaches the user.
    pub version: Option<Version>,
    /// The `#[cfg(...)]` configuration.
    pub cfg_set: Option<CfgSet>,
    /// The crate's dependencies.
    #[serde(default)]
    pub dependencies: BTreeMap<String, DependencySettings>,

    #[serde(default)]
    pub experimental_features: ExperimentalFeaturesConfig,
}

/// Tracked function to return the default settings for a crate.
/// This is used to initialize the default settings once, and return it by reference.
#[salsa::tracked(returns(ref))]
pub fn default_crate_settings(_db: &dyn Database) -> CrateSettings {
    CrateSettings::default()
}

/// The Cairo edition of a crate.
///
/// Editions are a mechanism to allow breaking changes in the compiler.
/// Compiler minor version updates will always support all editions supported by the previous
/// updates with the same major version. Compiler major version updates may remove support for older
/// editions. Editions may be added to provide features that are not backwards compatible, while
/// allowing users to opt in to them and prepare for later compiler updates.
#[derive(
    Clone, Copy, Debug, Default, Hash, PartialEq, Eq, Serialize, Deserialize, salsa::SalsaValue,
)]
pub enum Edition {
    /// The base edition, dated for the first release of the compiler.
    #[default]
    #[serde(rename = "2023_01")]
    V2023_01,
    #[serde(rename = "2023_10")]
    V2023_10,
    #[serde(rename = "2023_11")]
    V2023_11,
    #[serde(rename = "2024_07")]
    V2024_07,
    #[serde(rename = "2025_12")]
    V2025_12,
}
impl Edition {
    /// Returns the latest stable edition.
    ///
    /// This Cairo edition is recommended for use in new projects and, in case of existing projects,
    /// to migrate to when possible.
    pub const fn latest() -> Self {
        Self::V2025_12
    }

    /// The name of the prelude submodule of `core::prelude` for this compatibility version.
    pub fn prelude_submodule_name<'db>(&self, db: &'db dyn Database) -> SmolStrId<'db> {
        SmolStrId::from(
            db,
            match self {
                Self::V2023_01 => "v2023_01",
                Self::V2023_10 | Self::V2023_11 => "v2023_10",
                Self::V2024_07 | Self::V2025_12 => "v2024_07",
            },
        )
    }

    /// Whether to ignore visibility modifiers.
    pub fn ignore_visibility(&self) -> bool {
        match self {
            Self::V2023_01 | Self::V2023_10 => true,
            Self::V2023_11 | Self::V2024_07 | Self::V2025_12 => false,
        }
    }

    /// Whether to member access have the original type of the member.
    pub fn member_access_desnaps(&self) -> bool {
        match self {
            Self::V2023_01 | Self::V2023_10 | Self::V2023_11 | Self::V2024_07 => false,
            Self::V2025_12 => true,
        }
    }
}

/// The settings for a dependency.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct DependencySettings {
    /// A unique string allowing identifying different copies of the same dependency
    /// in the compilation unit.
    ///
    /// Usually such copies differ by their versions or sources (or both).
    /// It **must** be [`None`] for the core crate, for other crates it should be directly
    /// translated from their [`CrateIdentifier`].
    pub discriminator: Option<String>,
}

/// Configuration per crate.
#[derive(Clone, Debug, Default, Hash, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExperimentalFeaturesConfig {
    pub negative_impls: bool,
    /// Allows using associated item constraints.
    pub associated_item_constraints: bool,
    /// Allows using coupon types and coupon calls.
    ///
    /// Each function has an associated `Coupon` type, which represents paying the cost of the
    /// function before calling it.
    #[serde(default)]
    pub coupons: bool,
    /// Allows using user defined inline macros.
    #[serde(default)]
    pub user_defined_inline_macros: bool,
    /// Allows using representation pointer types (&T), which desugar to BoxTrait<@T>.
    #[serde(default)]
    pub repr_ptrs: bool,
}

/// Function to get a virtual file from an external id.
pub type ExtAsVirtual =
    Arc<dyn for<'a> Fn(&'a dyn Database, salsa::Id) -> &'a VirtualFile<'a> + Send + Sync>;

type OverrideMap = OrderedHashMap<FileInput, Arc<str>>;

/// A document's text is invalidated independently from the set of open documents.
#[salsa::input]
pub struct FileOverride {
    #[returns(ref)]
    text: Arc<str>,
}

type OverrideSlots = OrderedHashMap<FileInput, FileOverride>;

fn slots(
    db: &dyn Database,
    overrides: OverrideMap,
    durability: salsa::Durability,
) -> OverrideSlots {
    overrides
        .into_iter()
        .map(|(file, text)| (file, FileOverride::builder(text).durability(durability).new(db)))
        .collect()
}

#[salsa::input(constructor = from_slots)]
// TODO(eytan-starkware): Change this mechanism to hold input handles on the db struct outside
// salsa mechanism, and invalidate manually.
pub struct FilesGroupInput {
    /// Main input of the project. Lists all the crates configurations.
    #[returns(ref)]
    pub crate_configs: Option<OrderedHashMap<CrateInput, CrateConfigurationInput>>,
    /// Overrides for file content. Mostly used by language server and tests.
    #[returns(ref)]
    override_slots: Option<OverrideSlots>,
    /// A stable subset of a managed snapshot. The full map above
    /// remains authoritative for iteration and additional disk files.
    #[returns(ref)]
    base_slots: Option<OverrideSlots>,
    // TODO(yuval): consider moving this to a separate crate, or rename this crate.
    /// The compilation flags.
    #[returns(ref)]
    pub flags: Option<OrderedHashMap<FlagLongId, Flag>>,
    /// The `#[cfg(...)]` options.
    #[returns(ref)]
    pub cfg_set: Option<CfgSet>,
    #[returns(ref)]
    pub ext_as_virtual_obj: Option<ExtAsVirtual>,
}

// Preserve the bulk API used by language-server database migration. Only enumeration
// depends on every open document. A content query reads one document's Salsa input.
#[salsa::tracked]
impl FilesGroupInput {
    pub fn new(
        db: &dyn Database,
        crate_configs: Option<OrderedHashMap<CrateInput, CrateConfigurationInput>>,
        overrides: Option<OverrideMap>,
        flags: Option<OrderedHashMap<FlagLongId, Flag>>,
        cfg_set: Option<CfgSet>,
        ext: Option<ExtAsVirtual>,
    ) -> Self {
        Self::from_slots(
            db,
            crate_configs,
            overrides.map(|map| slots(db, map, salsa::Durability::LOW)),
            None,
            flags,
            cfg_set,
            ext,
        )
    }

    #[salsa::tracked(returns(ref))]
    pub fn file_overrides(self, db: &dyn Database) -> Option<OverrideMap> {
        Some(
            self.override_slots(db)
                .as_ref()?
                .iter()
                .map(|(file, slot)| (file.clone(), slot.text(db).clone()))
                .collect(),
        )
    }

    /// Treat a new user document as editable from its very first revision.
    /// Otherwise its first edit also invalidates medium-durability queries
    /// on unrelated libraries. This hint never disables a content update.
    fn open_snapshot(self, db: &mut dyn Database, snapshot: OverrideMap) {
        let core = self.crate_configs(db).as_ref().and_then(|configs| {
            let key = CrateInput::Real { name: CORELIB_CRATE_NAME.into(), discriminator: None };
            let DirectoryInput::Real(root) = &configs.get(&key)?.root else { return None };
            Some(root)
        });
        let initial: OverrideSlots = snapshot
            .into_iter()
            .map(|(file, text)| {
                let stability = match &file {
                    FileInput::OnDisk(path) if core.is_some_and(|root| path.starts_with(root)) => {
                        salsa::Durability::MEDIUM
                    }
                    _ => salsa::Durability::LOW,
                };
                (file, FileOverride::builder(text).durability(stability).new(db))
            })
            .collect();
        self.set_base_slots(db)
            .with_durability(salsa::Durability::MEDIUM)
            .to(Some(initial.clone()));
        self.set_override_slots(db).with_durability(salsa::Durability::LOW).to(Some(initial));
    }

    /// Replace a client-managed snapshot of source buffers. The caller must
    /// supply the complete set of overrides each time, including any unsaved
    /// edits. Files outside the set continue to come from disk.
    ///
    /// Keep the handle of every continuing file, including across reorders.
    /// Lower the durability of edited buffers only. Compare exact text, never
    /// timestamps or hashes. Republish the ordered map on structural changes.
    pub fn refresh_file_overrides(self, db: &mut dyn Database, snapshot: OverrideMap) {
        let Some(current) = self.override_slots(db).as_ref() else {
            let initial = slots(db, snapshot, salsa::Durability::MEDIUM);
            self.set_base_slots(db)
                .with_durability(salsa::Durability::MEDIUM)
                .to(Some(initial.clone()));
            self.set_override_slots(db).with_durability(salsa::Durability::LOW).to(Some(initial));
            return;
        };
        if !current.keys().eq(snapshot.keys()) {
            self.reconcile_membership(db, snapshot);
            return;
        }
        let changes: Vec<_> = current
            .values()
            .zip(snapshot)
            .filter_map(|(&slot, (_, text))| (slot.text(db) != &text).then_some((slot, text)))
            .collect();
        if changes.is_empty() {
            // Untracked files may still have changed since the last snapshot.
            db.synthetic_write(salsa::Durability::LOW);
        }
        for (slot, text) in changes {
            slot.set_text(db).with_durability(salsa::Durability::LOW).to(text);
        }
    }

    /// A full replacement also clears every old input. Here live handles
    /// are deliberately shared, so only clear the ones absent from `next`.
    fn reconcile_membership(self, db: &mut dyn Database, snapshot: OverrideMap) {
        let current = self.override_slots(db).as_ref().unwrap();
        let base = self.base_slots(db).as_ref();
        let mut retain = base.is_some_and(|base| {
            // Preserve precedence even if two virtual inputs intern to
            // one file. The base already covers every non-disk entry.
            let non_disk = |file: &&FileInput| !matches!(file, FileInput::OnDisk(_));
            !base.is_empty() && base.keys().filter(non_disk).eq(snapshot.keys().filter(non_disk))
        });
        // Look up each old key once. Map keys are unique, so two
        // continuing file handles can never occupy the same index.
        // Only a closed file can remove a member of the stable base.
        let mut by_index = vec![None; snapshot.len()];
        let mut closed = Vec::new();
        for (file, &slot) in current.iter() {
            if let Some(index) = snapshot.get_index_of(file) {
                by_index[index] = Some(slot);
            } else {
                closed.push(slot);
                if retain && base.is_some_and(|b| b.contains_key(file)) {
                    retain = false
                }
            }
        }
        let durability = if retain { salsa::Durability::LOW } else { salsa::Durability::MEDIUM };
        let mut edits = vec![];
        // Iterate the supplied map, preserving its exact key order.
        let next: OverrideSlots = snapshot
            .into_iter()
            .zip(by_index)
            .map(|((file, text), previous)| {
                let handle = match previous {
                    Some(slot) => {
                        if slot.text(db) != &text {
                            edits.push((slot, text));
                        }
                        slot
                    }
                    None => FileOverride::builder(text).durability(durability).new(db),
                };
                (file, handle)
            })
            .collect();
        if !retain {
            self.set_base_slots(db)
                .with_durability(salsa::Durability::MEDIUM)
                .to(Some(next.clone()));
        }
        self.set_override_slots(db).with_durability(salsa::Durability::LOW).to(Some(next));
        for (slot, text) in edits {
            slot.set_text(db).with_durability(salsa::Durability::LOW).to(text);
        }
        for slot in closed {
            slot.set_text(db).to(Arc::default());
        }
    }

    fn clear_base(self, db: &mut dyn Database) {
        if self.base_slots(db).is_some() {
            self.set_base_slots(db).with_durability(salsa::Durability::HIGH).to(None);
        }
    }

    /// A complete snapshot preserves the inputs of continuing files. Setting
    /// explicit durability replaces both membership and each supplied buffer.
    /// A client managing dependency snapshots can use MEDIUM and must explicitly
    /// update changed files. Individual edits demote only that file to LOW.
    pub fn set_file_overrides(
        self,
        db: &mut dyn Database,
    ) -> impl Setter<FieldTy = Option<OverrideMap>> + '_ {
        BulkOverrides { input: self, db, durability: None }
    }
}

struct BulkOverrides<'a> {
    input: FilesGroupInput,
    db: &'a mut dyn Database,
    durability: Option<salsa::Durability>,
}

impl Setter for BulkOverrides<'_> {
    type FieldTy = Option<OverrideMap>;

    fn with_durability(mut self, durability: salsa::Durability) -> Self {
        self.durability = Some(durability);
        self
    }

    fn to(self, value: Self::FieldTy) -> Self::FieldTy {
        let previous = self.input.file_overrides(self.db).clone();
        if self.durability.is_none()
            && let Some(snapshot) = value
        {
            // A continuing file can keep its slot even across reordering.
            // Explicit durability requests below must republish every slot,
            // including those whose content has not changed.
            if previous.as_ref().is_none_or(|map| map.is_empty()) && !snapshot.is_empty() {
                self.input.open_snapshot(self.db, snapshot);
            } else {
                self.input.refresh_file_overrides(self.db, snapshot);
            }
            return previous;
        }
        let next =
            value.map(|map| slots(self.db, map, self.durability.unwrap_or(salsa::Durability::LOW)));

        self.input.clear_base(self.db);
        let mut setter = self.input.set_override_slots(self.db);
        if let Some(durability) = self.durability {
            setter = setter.with_durability(durability);
        }
        let removed = setter.to(next);
        // Salsa retains input handles for the database lifetime. Release closed buffers.
        for (_, slot) in removed.into_iter().flatten() {
            slot.set_text(self.db).to(Arc::default());
        }
        previous
    }
}

#[salsa::tracked(returns(copy))]
pub fn files_group_input(db: &dyn Database) -> FilesGroupInput {
    FilesGroupInput::new(db, None, None, None, None, None)
}

/// Queries over the files group.
pub trait FilesGroup: Database {
    /// Interned version of `crate_configs_input`.
    fn crate_configs<'db>(&'db self) -> &'db OrderedHashMap<CrateId<'db>, CrateConfiguration<'db>> {
        crate_configs(self.as_dyn_database())
    }

    /// Interned version of `file_overrides_input`.
    fn file_overrides<'db>(&'db self) -> &'db OrderedHashMap<FileId<'db>, ArcStr> {
        file_overrides(self.as_dyn_database())
    }

    /// List of crates in the project.
    fn crates<'db>(&'db self) -> &'db [CrateId<'db>] {
        crates(self.as_dyn_database())
    }

    /// Configuration of the crate.
    fn crate_config<'db>(
        &'db self,
        crate_id: CrateId<'db>,
    ) -> Option<&'db CrateConfiguration<'db>> {
        crate_config(self.as_dyn_database(), crate_id)
    }

    /// Query for the file contents. This takes overrides into consideration.
    fn file_content<'db>(&'db self, file_id: FileId<'db>) -> Option<&'db str> {
        file_content(self.as_dyn_database(), file_id).as_ref().map(|content| content.as_ref())
    }

    fn file_summary<'db>(&'db self, file_id: FileId<'db>) -> Option<&'db FileSummary> {
        file_summary(self.as_dyn_database(), file_id)
    }

    /// Query for the blob content.
    fn blob_content<'db>(&'db self, blob_id: BlobId<'db>) -> Option<&'db [u8]> {
        blob_content(self.as_dyn_database(), blob_id)
    }

    /// Creates an input file from an interned file id.
    fn file_input<'db>(&'db self, file_id: FileId<'db>) -> &'db FileInput {
        file_input(self.as_dyn_database(), file_id)
    }

    /// Creates an input crate from an interned crate id.
    fn crate_input<'db>(&'db self, crt: CrateId<'db>) -> &'db CrateInput {
        crate_input(self.as_dyn_database(), crt)
    }

    /// Merges specified [`CfgSet`] into one already stored in this db.
    fn use_cfg(&mut self, cfg_set: &CfgSet) {
        let db_ref = self.as_dyn_database();
        let existing = cfg_set_helper(db_ref);
        let merged = existing.union(cfg_set);
        files_group_input(db_ref).set_cfg_set(self).to(Some(merged));
    }

    /// Returns the cfg set.
    fn cfg_set(&self) -> &CfgSet {
        cfg_set_helper(self.as_dyn_database())
    }
}

impl<T: Database + ?Sized> FilesGroup for T {}

pub fn init_files_group<'db>(db: &mut (dyn Database + 'db)) {
    // Initialize inputs.
    let inp = files_group_input(db);
    inp.set_base_slots(db).with_durability(salsa::Durability::HIGH).to(None);
    inp.set_file_overrides(db)
        .with_durability(salsa::Durability::MEDIUM)
        .to(Some(Default::default()));
    inp.set_crate_configs(db)
        .with_durability(salsa::Durability::MEDIUM)
        .to(Some(Default::default()));
    inp.set_flags(db).with_durability(salsa::Durability::MEDIUM).to(Some(Default::default()));
    inp.set_cfg_set(db).with_durability(salsa::Durability::MEDIUM).to(Some(Default::default()));
}

pub fn set_crate_configs_input(
    db: &mut dyn Database,
    crate_configs: Option<OrderedHashMap<CrateInput, CrateConfigurationInput>>,
) {
    files_group_input(db)
        .set_crate_configs(db)
        .with_durability(salsa::Durability::MEDIUM)
        .to(crate_configs);
}

#[salsa::tracked(returns(ref))]
pub fn file_overrides<'db>(db: &'db dyn Database) -> OrderedHashMap<FileId<'db>, ArcStr> {
    let inp = files_group_input(db).file_overrides(db).as_ref().expect("file_overrides is not set");
    inp.iter()
        .map(|(file_id, content)| {
            (file_id.clone().into_file_long_id(db).intern(db), ArcStr::new(content.clone()))
        })
        .collect()
}

#[salsa::tracked(returns(ref))]
pub fn crate_configs<'db>(
    db: &'db dyn Database,
) -> OrderedHashMap<CrateId<'db>, CrateConfiguration<'db>> {
    let inp = files_group_input(db).crate_configs(db).as_ref().expect("crate_configs is not set");
    inp.iter()
        .map(|(crate_input, config)| {
            (
                crate_input.clone().into_crate_long_id(db).intern(db),
                config.clone().into_crate_configuration(db),
            )
        })
        .collect()
}

#[salsa::tracked(returns(ref))]
fn file_input(db: &dyn Database, file_id: FileId<'_>) -> FileInput {
    file_id.long(db).into_file_input(db)
}

#[salsa::tracked(returns(ref))]
fn crate_input(db: &dyn Database, crt: CrateId<'_>) -> CrateInput {
    crt.long(db).clone().into_crate_input(db)
}

#[salsa::tracked(returns(ref))]
fn crate_configuration_input_helper(
    db: &dyn Database,
    _tracked: Tracked,
    config: CrateConfiguration<'_>,
) -> CrateConfigurationInput {
    config.clone().into_crate_configuration_input(db)
}

fn crate_configuration_input<'db>(
    db: &'db dyn Database,
    config: CrateConfiguration<'db>,
) -> &'db CrateConfigurationInput {
    crate_configuration_input_helper(db, (), config)
}

pub fn init_dev_corelib(db: &mut dyn salsa::Database, core_lib_dir: PathBuf) {
    let core = CrateLongId::core(db).intern(db);
    let root = CrateConfiguration {
        root: Directory::Real(core_lib_dir),
        settings: CrateSettings {
            name: None,
            edition: Edition::V2025_12,
            version: Version::parse(CORELIB_VERSION).ok(),
            cfg_set: Default::default(),
            dependencies: Default::default(),
            experimental_features: ExperimentalFeaturesConfig {
                negative_impls: true,
                associated_item_constraints: true,
                coupons: true,
                user_defined_inline_macros: true,
                repr_ptrs: true,
            },
        },
        cache_file: None,
    };
    let crate_configs = update_crate_configuration_input_helper(db, core, Some(root));
    set_crate_configs_input(db, Some(crate_configs));
}

/// Updates crate configuration input for standalone use.
pub fn update_crate_configuration_input_helper(
    db: &dyn Database,
    crt: CrateId<'_>,
    root: Option<CrateConfiguration<'_>>,
) -> OrderedHashMap<CrateInput, CrateConfigurationInput> {
    let crt = db.crate_input(crt);
    let db_ref: &dyn Database = db;
    let mut crate_configs = files_group_input(db_ref).crate_configs(db_ref).clone().unwrap();
    match root {
        Some(root) => crate_configs.insert(crt.clone(), db.crate_configuration_input(root).clone()),
        None => crate_configs.swap_remove(crt),
    };
    crate_configs
}

/// Sets the root directory of the crate. None value removes the crate.
#[macro_export]
macro_rules! set_crate_config {
    ($self:expr, $crt:expr, $root:expr) => {
        let crate_configs = $crate::db::update_crate_configuration_input_helper($self, $crt, $root);
        $crate::db::set_crate_configs_input($self, Some(crate_configs));
    };
}

/// Updates file overrides input for standalone use.
pub fn update_file_overrides_input_helper(
    db: &dyn Database,
    file: FileInput,
    content: Option<Arc<str>>,
) -> OrderedHashMap<FileInput, Arc<str>> {
    let db_ref: &dyn Database = db;
    let mut overrides = files_group_input(db_ref).file_overrides(db_ref).clone().unwrap();
    match content {
        Some(content) => overrides.insert(file, content),
        None => overrides.swap_remove(&file),
    };
    overrides
}

/// Update the membership map only when a file is opened or closed.
pub fn set_file_override(db: &mut dyn Database, file: FileInput, content: Option<Arc<str>>) {
    let input = files_group_input(db);
    let current = input.override_slots(db).as_ref().expect("file_overrides is not set");
    match (current.get(&file).copied(), content) {
        (Some(slot), Some(text)) => {
            // An editor may replace a previously stable source. Salsa invalidates
            // readers at the old durability before demoting the active buffer.
            slot.set_text(db).with_durability(salsa::Durability::LOW).to(text);
        }
        (None, None) => {}
        (_, replacement) => {
            let mut next = current.clone();
            if let Some(text) = replacement {
                next.insert(file, FileOverride::new(db, text));
            } else {
                let closed = next.swap_remove(&file).unwrap();
                closed.set_text(db).to(Arc::default());
            }
            input.clear_base(db);
            input.set_override_slots(db).to(Some(next));
        }
    }
}

/// Overrides file content. None value removes the override.
#[macro_export]
macro_rules! override_file_content {
    ($self:expr, $file:expr, $content:expr) => {
        let file = $self.file_input($file).clone();
        $crate::db::set_file_override($self, file, $content);
    };
}

fn cfg_set_helper(db: &dyn Database) -> &CfgSet {
    files_group_input(db).cfg_set(db).as_ref().expect("cfg_set is not set")
}

#[salsa::tracked(returns(ref))]
fn crates<'db>(db: &'db dyn Database) -> Vec<CrateId<'db>> {
    // TODO(spapini): Sort for stability.
    db.crate_configs().keys().copied().collect()
}

/// Tracked function to return the configuration of a crate.
#[salsa::tracked(returns(ref))]
fn crate_config_helper<'db>(
    db: &'db dyn Database,
    crt: CrateId<'db>,
) -> Option<CrateConfiguration<'db>> {
    match crt.long(db) {
        CrateLongId::Real { .. } => db.crate_configs().get(&crt).cloned(),
        CrateLongId::Virtual { name: _, file_id, settings, cache_file } => {
            Some(CrateConfiguration {
                root: Directory::Virtual {
                    files: BTreeMap::from([("lib.cairo".to_string(), *file_id)]),
                    dirs: Default::default(),
                },
                settings: toml::from_str(settings)
                    .expect("Failed to parse virtual crate settings."),
                cache_file: *cache_file,
            })
        }
    }
}

/// Returns a reference to the configuration of a crate.
/// This is a wrapper around the tracked function `crate_config_helper` to return a
/// reference to a type unsupported by salsa tracked functions.
fn crate_config<'db>(
    db: &'db dyn Database,
    crt: CrateId<'db>,
) -> Option<&'db CrateConfiguration<'db>> {
    crate_config_helper(db, crt).as_ref()
}

#[salsa::tracked]
fn priv_raw_file_content<'db>(db: &'db dyn Database, file: FileId<'db>) -> Option<SmolStrId<'db>> {
    match file.long(db) {
        FileLongId::OnDisk(path) => {
            // This does not result in performance cost due to OS caching and the fact that salsa
            // will re-execute only this single query if the file content did not change.
            db.report_untracked_read();

            match fs::read_to_string(path) {
                Ok(content) => Some(SmolStrId::new(db, SmolStr::new(content))),
                Err(_) => None,
            }
        }
        FileLongId::Virtual(virt) => Some(virt.content),
        FileLongId::External(external_id) => Some(ext_as_virtual(db, *external_id).content),
    }
}

/// Tracked function to compute the [FileSummary] of a file.
#[salsa::tracked(returns(ref))]
fn file_summary_helper<'db>(db: &'db dyn Database, file: FileId<'db>) -> Option<FileSummary> {
    let content = db.file_content(file)?;
    let mut line_offsets = vec![TextOffset::START];
    let mut offset = TextOffset::START;
    for ch in content.chars() {
        offset = offset.add_width(TextWidth::from_char(ch));
        if ch == '\n' {
            line_offsets.push(offset);
        }
    }
    Some(FileSummary { line_offsets, last_offset: offset })
}

#[salsa::tracked(returns(ref))]
fn override_handles<'db>(db: &'db dyn Database) -> OrderedHashMap<FileId<'db>, FileOverride> {
    files_group_input(db)
        .override_slots(db)
        .as_ref()
        .expect("file_overrides is not set")
        .iter()
        .map(|(file, slot)| (file.clone().into_file_long_id(db).intern(db), *slot))
        .collect()
}

#[salsa::tracked(returns(ref))]
fn base_handles<'db>(db: &'db dyn Database) -> Option<OrderedHashMap<FileId<'db>, FileOverride>> {
    Some(
        files_group_input(db)
            .base_slots(db)
            .as_ref()?
            .iter()
            .map(|(file, slot)| (file.clone().into_file_long_id(db).intern(db), *slot))
            .collect(),
    )
}

/// Query implementation of [FilesGroup::file_content].
#[salsa::tracked(returns(ref))]
fn file_content<'db>(db: &'db dyn Database, file_id: FileId<'db>) -> Option<Arc<str>> {
    let slot = match base_handles(db) {
        Some(base)
            if base.contains_key(&file_id)
                || !matches!(file_id.long(db), FileLongId::OnDisk(_)) =>
        {
            base.get(&file_id)
        }
        _ => override_handles(db).get(&file_id),
    };
    slot.map(|slot| slot.text(db).clone()).or_else(|| {
        priv_raw_file_content(db, file_id).map(|content| content.long(db).clone().into())
    })
}

/// Returns a reference to the [FileSummary] of a file.
/// This is a wrapper around the tracked function `file_summary_helper` to return a
/// reference to a type unsupported by salsa tracked functions.
fn file_summary<'db>(db: &'db dyn Database, file: FileId<'db>) -> Option<&'db FileSummary> {
    file_summary_helper(db, file).as_ref()
}

/// Tracked function to return the blob's content.
#[salsa::tracked(returns(ref))]
fn blob_content_helper<'db>(db: &'db dyn Database, blob: BlobId<'db>) -> Option<Vec<u8>> {
    blob.long(db).content()
}

/// Wrapper around the tracked function `blob_content_helper` to return a
/// reference to a type unsupported by salsa tracked functions.
fn blob_content<'db>(db: &'db dyn Database, blob: BlobId<'db>) -> Option<&'db [u8]> {
    blob_content_helper(db, blob).as_ref().map(|content| content.as_slice())
}

/// Returns the location of the originating user code.
pub fn get_originating_location<'db>(
    db: &'db dyn Database,
    mut location: SpanInFile<'db>,
    mut parent_files: Option<&mut Vec<FileId<'db>>>,
) -> SpanInFile<'db> {
    if let Some(ref mut parent_files) = parent_files {
        parent_files.push(location.file_id);
    }
    while let Some((parent, code_mappings)) = get_parent_and_mapping(db, location.file_id) {
        location.file_id = parent.file_id;
        if let Some(ref mut parent_files) = parent_files {
            parent_files.push(location.file_id);
        }
        location.span = translate_location(code_mappings, location.span).unwrap_or(parent.span);
    }
    location
}

/// This function finds a span in original code that corresponds to the provided span in the
/// generated code, using the provided code mappings.
///
/// Code mappings describe a mapping between the original code and the generated one.
/// Each mapping has a resulting span in a generated file and an origin in the original file.
///
/// If any of the provided mappings fully contains the span, origin span of the mapping will be
/// returned. Otherwise, the function will try to find a span that is a result of a concatenation of
/// multiple consecutive mappings.
pub fn translate_location(code_mapping: &[CodeMapping], span: TextSpan) -> Option<TextSpan> {
    // If any of the mappings fully contains the span, return the origin span of the mapping.
    if let Some(containing) = code_mapping.iter().find(|mapping| {
        mapping.span.contains(span) && !matches!(mapping.origin, CodeOrigin::CallSite(_))
    }) {
        // Found a span that fully contains the current one - translates it.
        return containing.translate(span);
    }

    // Find all mappings that have non-empty intersection with the provided span.
    let intersecting_mappings = || {
        code_mapping.iter().filter(|mapping| {
            // Omit mappings to the left or to the right of current span.
            mapping.span.end > span.start && mapping.span.start < span.end
        })
    };

    // Call site can be treated as default origin.
    let call_site = intersecting_mappings()
        .find(|mapping| {
            mapping.span.contains(span) && matches!(mapping.origin, CodeOrigin::CallSite(_))
        })
        .and_then(|containing| containing.translate(span));

    let mut matched = intersecting_mappings()
        .filter(|mapping| matches!(mapping.origin, CodeOrigin::Span(_)))
        .collect::<Vec<_>>();

    // If no mappings intersect with the span, translation is impossible.
    if matched.is_empty() {
        return call_site;
    }

    // Take the first mapping to the left.
    matched.sort_by_key(|mapping| mapping.span);
    let (first, matched) = matched.split_first().expect("non-empty vec always has first element");

    // Find the last mapping which consecutively follows the first one.
    // Note that all spans here intersect with the given one.
    let mut last = first;
    for mapping in matched {
        if mapping.span.start > last.span.end {
            break;
        }

        let mapping_origin =
            mapping.origin.as_span().expect("mappings with start origin should be filtered out");
        let last_origin =
            last.origin.as_span().expect("mappings with start origin should be filtered out");
        // Make sure, the origins are consecutive.
        if mapping_origin.start > last_origin.end {
            break;
        }

        last = mapping;
    }

    // We construct new span from the first and last mappings.
    // If the new span does not contain the original span, there is no translation.
    let constructed_span = TextSpan::new(first.span.start, last.span.end);
    if !constructed_span.contains(span) {
        return call_site;
    }

    // We use the boundaries of the first and last mappings to calculate new span origin.
    let start = match first.origin {
        CodeOrigin::Start(origin_start) => origin_start.add_width(span.start - first.span.start),
        CodeOrigin::Span(span) => span.start,
        CodeOrigin::CallSite(span) => span.start,
    };

    let end = match last.origin {
        CodeOrigin::Start(_) => start.add_width(span.width()),
        CodeOrigin::Span(span) => span.end,
        CodeOrigin::CallSite(span) => span.start,
    };

    Some(TextSpan::new(start, end))
}

/// Returns the parent file and the code mappings of the file.
pub fn get_parent_and_mapping<'db>(
    db: &'db dyn Database,
    file_id: FileId<'db>,
) -> Option<(SpanInFile<'db>, &'db [CodeMapping])> {
    let vf = match file_id.long(db) {
        FileLongId::OnDisk(_) => return None,
        FileLongId::Virtual(vf) => vf,
        FileLongId::External(id) => ext_as_virtual(db, *id),
    };
    Some((vf.parent?, &vf.code_mappings))
}

/// Returns the virtual file matching the external id. Panics if the id is not found.
pub fn ext_as_virtual<'db>(db: &'db dyn Database, id: salsa::Id) -> &'db VirtualFile<'db> {
    files_group_input(db)
        .ext_as_virtual_obj(db)
        .as_ref()
        .expect("`ext_as_virtual` was not set as input.")(db, id)
}

/// Non-pub queries over the files group.
trait PrivFilesGroup: Database {
    /// Creates an input crate configuration from a [`CrateConfiguration`].
    fn crate_configuration_input<'db>(
        &'db self,
        config: CrateConfiguration<'db>,
    ) -> &'db CrateConfigurationInput {
        crate_configuration_input(self.as_dyn_database(), config)
    }
}

impl<T: Database + ?Sized> PrivFilesGroup for T {}
