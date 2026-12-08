import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! The power-gap inequality on a pair of edges. -/
namespace Sechsklassen.FuenfLuecke

private theorem wachstum (n : ℕ) : 5*(4+n)≤3^(3+n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 3+(n+1)=(3+n)+1 by omega,pow_succ]
    omega

theorem potenzluecke {F h k : ℕ} (fh : 3≤F) (hh : 3≤h)
    (lo : F^h<3*2^k) : 5*h≤2^k := by
  by_cases small : h=3
  · subst h
    have low := Nat.pow_le_pow_left fh 3
    have k4 : 4≤k := by
      by_contra! h
      interval_cases k <;> norm_num at lo low <;> omega
    exact (by decide : 5*3≤2^4).trans (Nat.pow_le_pow_right (by decide) k4)
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 4≤h by omega)
    have low : 3^(3+l)*3 ≤ F^(4+l) := calc
      _ = 3^(4+l) := by rw [show 4+l=3+l+1 by omega,pow_succ]
      _ ≤ _ := Nat.pow_le_pow_left fh _
    have bound := wachstum l
    omega

theorem kein_ganzzahliges_paar {F h i j : ℕ} {C P Q : ℤ}
    (fh : 3≤F) (odd : Odd F) (hh : 3≤h) (nz : C≠0) (cap : C.natAbs<5*h)
    (eq : C*(F:ℤ)^h=P*2^i-Q*2^j)
    (lo : F^h<3*2^i) (hi : F^h<3*2^j) : False := by
  let k := min i j
  have ki : k ≤ i := min_le_left _ _
  have kj : k ≤ j := min_le_right _ _
  have ld : (2:ℤ)^k ∣ C*(F:ℤ)^h := by
    rw [eq]
    exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow 2 ki) _)
      (dvd_mul_of_dvd_right (pow_dvd_pow 2 kj) _)
  have dn := Int.natAbs_dvd_natAbs.mpr ld
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at dn
  have cp : (2^k).Coprime (F^h) := ((Nat.coprime_two_left.mpr odd).pow_left k).pow_right h
  have onlyC : 2^k ∣ C.natAbs := cp.dvd_of_dvd_mul_right dn
  have upper := Nat.le_of_dvd (Int.natAbs_pos.mpr nz) onlyC
  have close : F^h<3*2^k := by
    rcases le_total i j with ij|ji
    · simpa [k,min_eq_left ij] using lo
    · simpa [k,min_eq_right ji] using hi
  exact (Nat.not_le_of_gt cap) ((potenzluecke fh hh close).trans upper)

#print axioms potenzluecke
#print axioms kein_ganzzahliges_paar
end Sechsklassen.FuenfLuecke
