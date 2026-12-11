import Std

namespace CairoCryptoCosts

def rcBound : Nat := 2 ^ 128
def cairoPrime : Nat := 2 ^ 251 + 17 * 2 ^ 192 + 1

private theorem divisor_fits (d : Nat) (mul_bound : rcBound * d < cairoPrime) :
    d ≤ rcBound := by
  by_cases h : d ≤ rcBound
  · exact h
  · have le : rcBound * rcBound ≤ rcBound * d := Nat.mul_le_mul_left _ (by omega)
    have lt : cairoPrime < rcBound * rcBound := by decide
    omega

/-- A second range check on the shifted remainder proves the strict divisor bound.
The left-hand side models the canonical value seen by Cairo's range-check builtin. -/
theorem shifted_remainder (d r : Nat)
    (d_small : d ≤ rcBound) (r_range : r < rcBound) :
    (r + (rcBound - d)) % cairoPrime < rcBound ↔ r < d := by
  have no_wrap : r + (rcBound - d) < cairoPrime := by
    have h : rcBound + rcBound < cairoPrime := by decide
    omega
  rw [Nat.mod_eq_of_lt no_wrap]
  omega

/-- With a canonical dividend and the compiler's bound on a constant divisor,
the three range checks and the field equation force the exact integer quotient
and remainder, even with adversarial hint outputs. -/
theorem div_rem_sound (a d q r : Nat)
    (mul_bound : rcBound * d < cairoPrime)
    (q_check : q < rcBound) (r_check : r < rcBound)
    (shifted_check : (r + (rcBound - d)) % cairoPrime < rcBound)
    (field_eq : (q * d + r) % cairoPrime = a) :
    q = a / d ∧ r = a % d := by
  have r_lt := (shifted_remainder d r (divisor_fits d mul_bound) r_check).mp shifted_check
  have sum_lt : q * d + r < (q + 1) * d := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have sum_canonical : q * d + r < cairoPrime :=
    Nat.lt_trans (Nat.lt_of_lt_of_le sum_lt (Nat.mul_le_mul_right d (by omega))) mul_bound
  have eq : q * d + r = a := by
    simpa only [Nat.mod_eq_of_lt sum_canonical] using field_eq
  have q_eq : a / d = q := Nat.div_eq_of_lt_le (by omega) (by omega)
  have r_eq : a % d = r := by
    rw [← eq, Nat.mul_comm q d, Nat.mul_add_mod, Nat.mod_eq_of_lt r_lt]
  exact ⟨q_eq.symm, r_eq.symm⟩

/-- Honest quotient and remainder satisfy every check if the quotient fits. -/
theorem div_rem_complete (a d maxDividend : Nat)
    (a_canonical : a < cairoPrime) (a_fits : a ≤ maxDividend)
    (d_pos : 0 < d) (mul_bound : rcBound * d < cairoPrime)
    (q_max : maxDividend / d < rcBound) :
    a / d < rcBound ∧ a % d < rcBound ∧
    (a % d + (rcBound - d)) % cairoPrime < rcBound ∧
    (a / d * d + a % d) % cairoPrime = a := by
  have r_lt := Nat.mod_lt a d_pos
  have r_fits : a % d < rcBound := Nat.lt_of_lt_of_le r_lt (divisor_fits d mul_bound)
  have q_fits : a / d < rcBound := Nat.lt_of_le_of_lt (Nat.div_le_div_right a_fits) q_max
  have d_small := divisor_fits d mul_bound
  refine ⟨q_fits, r_fits, (shifted_remainder d (a % d) d_small r_fits).mpr r_lt, ?_⟩
  rw [Nat.mul_comm (a / d) d, Nat.div_add_mod, Nat.mod_eq_of_lt a_canonical]

/-- Joining two bounded words fits in twice the width, with no field wrap, and
recovers the original words when split. -/
theorem join_words (base high low : Nat)
    (high_fits : high < base) (low_fits : low < base)
    (fits_field : base * base ≤ cairoPrime) :
    high * base + low < base * base ∧
    (high * base + low) % cairoPrime = high * base + low ∧
    (high * base + low) / base = high ∧ (high * base + low) % base = low := by
  have h : high * base + low < (high + 1) * base := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have packed_fits := Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right base (by omega : high + 1 ≤ base))
  refine ⟨packed_fits, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le packed_fits fits_field), ?_, ?_⟩
  · exact Nat.div_eq_of_lt_le (by omega) h
  · rw [Nat.mul_comm high base, Nat.mul_add_mod, Nat.mod_eq_of_lt low_fits]

end CairoCryptoCosts
