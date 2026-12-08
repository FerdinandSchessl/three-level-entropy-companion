import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Localization.Rat
import Mathlib.Tactic

/-! The constant endpoint of the Laurent polynomial in the rank-one case.
After shifting integral powers, the reduced ordinary rational numerator
divides one, three or four.  The bound on the rational generator uses
only this endpoint.
-/

namespace ThermalRankOne

open Polynomial

private theorem num_dvd_eval_zero {R : ℚ} {P : ℤ[X]}
    (h : aeval R P = 0) : R.num ∣ P.eval 0 := by
  rw [← coeff_zero_eq_eval_zero]
  exact R.isFractionRingNum.dvd_iff_dvd_left.mp (num_dvd_of_is_root h)

/-- The sign of the shifted exponent selects the constant endpoint. -/
theorem endpoint {R : ℚ} (hR : R ≠ 0) {j k l : ℕ}
    (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (n : ℤ)
    (heq : (R^j-1)^2 = 4 * R^n * (R^k-1) * (R^l-1)) :
    R.num ∣ (if 0 < n then 1 else if n = 0 then 3 else 4 : ℤ) := by
  have hj' := Nat.ne_of_gt hj
  have hk' := Nat.ne_of_gt hk
  have hl' := Nat.ne_of_gt hl
  have zj : (0 : ℤ)^j = 0 := zero_pow hj'
  have zk : (0 : ℤ)^k = 0 := zero_pow hk'
  have zl : (0 : ℤ)^l = 0 := zero_pow hl'
  cases n with
  | ofNat a =>
    let P : ℤ[X] := (X^j-1)^2 - 4 * X^a * (X^k-1) * (X^l-1)
    have hroot : aeval R P = 0 := by
      simpa [P, sub_eq_zero, map_ofNat] using heq
    have hdvd := num_dvd_eval_zero hroot
    cases a with
    | zero =>
      norm_num [P] at hdvd ⊢
      norm_num [zj, zk, zl] at hdvd
      simpa using hdvd
    | succ b =>
      have zp : (0 : ℤ)^(b+1) = 0 := zero_pow (by omega)
      norm_num [P] at hdvd ⊢
      norm_num [zj, zp] at hdvd
      exact hdvd
  | negSucc b =>
    let P : ℤ[X] := X^(b+1) * (X^j-1)^2 - 4 * (X^k-1) * (X^l-1)
    have hroot : aeval R P = 0 := by
      simp only [P, map_sub, map_mul, map_pow, aeval_X, map_one, map_ofNat, sub_eq_zero]
      rw [heq, zpow_negSucc]
      field_simp
    have hdvd := num_dvd_eval_zero hroot
    have zp : (0 : ℤ)^(b+1) = 0 := zero_pow (by omega)
    norm_num [P] at hdvd ⊢
    norm_num [zk, zl, zp] at hdvd
    simpa using hdvd

/-- A rational generator above one satisfying the rank-one identity
has numerator at most four and is at least four thirds. -/
theorem generator_bound {R : ℚ} (hR : 1 < R) {j k l : ℕ}
    (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (n : ℤ)
    (heq : (R^j-1)^2 = 4 * R^n * (R^k-1) * (R^l-1)) :
    R.num ≤ 4 ∧ 4/3 ≤ R := by
  have h := endpoint (by linarith : R ≠ 0) hj hk hl n heq
  have hnum : R.num ≤ 4 := by
    split at h
    · have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) h
      omega
    · split at h
      · have := Int.le_of_dvd (by decide : (0 : ℤ) < 3) h
        omega
      · exact Int.le_of_dvd (by decide : (0 : ℤ) < 4) h
  refine ⟨hnum, ?_⟩
  have hden : (0 : ℚ) < R.den := by exact_mod_cast R.den_pos
  rw [← R.num_div_den] at hR ⊢
  have hlt := (lt_div_iff₀ hden).mp hR
  rw [one_mul] at hlt
  have hlt' : (R.den : ℤ) < R.num := by exact_mod_cast hlt
  have hcross : 4 * (R.den : ℤ) ≤ 3 * R.num := by omega
  apply (le_div_iff₀ hden).mpr
  linarith only [show 4 * (R.den : ℚ) ≤ 3 * (R.num : ℚ) by exact_mod_cast hcross]

/-- The outer-edge bound excludes the rank-one power identity. -/
theorem impossible_small_edge {R : ℚ} (hR : 1 < R) {j k l : ℕ}
    (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (n : ℤ) (hsmall : R^k < 4/3)
    (heq : (R^j-1)^2 = 4 * R^n * (R^k-1) * (R^l-1)) : False :=
  (not_lt_of_ge ((generator_bound hR hj hk hl n heq).2.trans
    (le_self_pow₀ hR.le hk.ne'))) hsmall

end ThermalRankOne
