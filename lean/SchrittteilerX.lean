import SternRoh
import Mathlib.Tactic

/-! Valuations at primes dividing the common step. -/
namespace IsoliertesX
open Vierstern

theorem schrittteiler {r : Raw} (ord : Ordered r) (pr : Primitive r)
    (eqn : EqualProduct r) {s : ℕ} (hv : s ∣ r.v) (hc : s ∣ r.c) (ht : s ∣ r.t) (p : ℕ) :
    (s:ℤ) ∣ vp p (A r) - vp p r.a := by
  have hb : s ∣ b r := dvd_add hv (dvd_mul_of_dvd_right ht 2)
  have common : Nat.gcd s r.a ∣ 1 := by
    rw [← show Nat.gcd (Nat.gcd r.a (b r)) (Nat.gcd r.c r.t) = 1 from pr]
    exact Nat.dvd_gcd (Nat.dvd_gcd (Nat.gcd_dvd_right ..) ((Nat.gcd_dvd_left ..).trans hb))
      (Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans hc) ((Nat.gcd_dvd_left ..).trans ht))
  have copr : Int.gcd (s:ℤ) (r.a:ℤ) = 1 := by
    simpa [Int.gcd] using Nat.eq_one_of_dvd_one common
  apply Int.dvd_of_dvd_mul_right_of_gcd_one (b := (r.a:ℤ)) _ copr
  obtain ⟨i,hi⟩ := hc
  obtain ⟨j,hj⟩ := hv
  obtain ⟨k,hk⟩ := ht
  refine ⟨(i:ℤ)*vp p r.c + (j+2*k:ℤ)*vp p (b r) - (i+k:ℤ)*vp p (w r)
          - (j:ℤ)*vp p r.v - (k:ℤ)*vp p (A r),?_⟩
  have row := product_row ord eqn p
  have hA : (A r:ℤ) = r.a+s*(k:ℤ) := by unfold A; rw [hk]; push_cast; ring
  have hB : (b r:ℤ) = s*((j:ℤ)+2*k) := by unfold b; rw [hj,hk]; push_cast; ring
  have hW : (w r:ℤ) = s*((i:ℤ)+k) := by unfold w; rw [hi,hk]; push_cast; ring
  have hI : (r.c:ℤ) = s*(i:ℤ) := by exact_mod_cast hi
  have hJ : (r.v:ℤ) = s*(j:ℤ) := by exact_mod_cast hj
  rw [hA,hB,hW,hI,hJ] at row
  linear_combination -row

end IsoliertesX
