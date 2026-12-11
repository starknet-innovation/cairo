import Std

namespace DirectVerification

-- For SHAKE-128s, WOTS+ has 32 message digits in base 16 and three
-- checksum digits. The checksum is 480 minus the sum of the message digits.
def checksumDigitSum (c : Nat) : Nat := c % 16 + c / 16 % 16 + c / 256

def chainHashes (checksum : Nat) : Nat :=
  35 * 15 - ((32 * 15 - checksum) + checksumDigitSum checksum)

theorem oneLayerBound (checksum : Nat) (h : checksum ≤ 480) :
    45 ≤ chainHashes checksum ∧ chainHashes checksum ≤ 510 := by
  have div_eq : checksum / 16 / 16 = checksum / 256 :=
    Nat.div_div_eq_div_mul checksum 16 16
  unfold chainHashes checksumDigitSum
  omega

def blocks (bytes : Nat) : Nat := bytes / 136 + 1

-- Empty context and one 32-byte message. A full-rate input still needs its
-- SHAKE padding block. The 14 FORS roots give such an input.
def fixedPermutations : Nat :=
  blocks 82 + 14 * (blocks 64 + 12 * blocks 80)
  + blocks (48 + 14 * 16)
  + 7 * (blocks (48 + 35 * 16) + 9 * blocks 80)

theorem fixedCount : fixedPermutations = 284 := by decide

def fixedHashCalls : Nat := 1 + 14 * (1 + 12) + 1 + 7 * (1 + 9)

theorem additionalPermutations : fixedPermutations - fixedHashCalls = 30 := by decide

theorem totalBound (c0 c1 c2 c3 c4 c5 c6 : Nat)
    (h0 : c0 ≤ 480) (h1 : c1 ≤ 480) (h2 : c2 ≤ 480) (h3 : c3 ≤ 480)
    (h4 : c4 ≤ 480) (h5 : c5 ≤ 480) (h6 : c6 ≤ 480) :
    let n := fixedPermutations + chainHashes c0 + chainHashes c1 + chainHashes c2
      + chainHashes c3 + chainHashes c4 + chainHashes c5 + chainHashes c6
    599 ≤ n ∧ n ≤ 3854 := by
  rw [fixedCount]
  have b0 := oneLayerBound c0 h0
  have b1 := oneLayerBound c1 h1
  have b2 := oneLayerBound c2 h2
  have b3 := oneLayerBound c3 h3
  have b4 := oneLayerBound c4 h4
  have b5 := oneLayerBound c5 h5
  have b6 := oneLayerBound c6 h6
  omega

-- The fixed work has 30 additional permutations in multi-block calls.
-- v0.14.4 models 165,137 gas per permutation and 10,000 per syscall.
theorem oldHashGasFloor (n : Nat) (h : 599 ≤ n) :
    104607063 ≤ 165137 * n + 10000 * (n - 30) := by omega

end DirectVerification
