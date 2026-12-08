import SternRoh
import Mathlib.Tactic

/-! Valuations at step primes on a free edge. -/
namespace FuenfPopulation
open Vierstern

theorem schrittteiler {r : Raw} (ord : Ordered r) (prim : Primitive r)
    (eqn : EqualProduct r) {s : ℕ} (ha : s ∣ r.a) (hv : s ∣ r.v) (ht : s ∣ r.t) (p : ℕ) :
    (s:ℤ) ∣ vp p (w r) - vp p r.c := by
  have hb : s ∣ b r := dvd_add hv (dvd_mul_of_dvd_right ht 2)
  have common : Nat.gcd s r.c ∣ 1 := by
    rw [← show Nat.gcd (Nat.gcd r.a (b r)) (Nat.gcd r.c r.t) = 1 from prim]
    exact Nat.dvd_gcd (Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans ha)
      ((Nat.gcd_dvd_left ..).trans hb)) (Nat.dvd_gcd (Nat.gcd_dvd_right ..)
      ((Nat.gcd_dvd_left ..).trans ht))
  have copr : Int.gcd (s:ℤ) (r.c:ℤ) = 1 := by
    simpa [Int.gcd] using Nat.eq_one_of_dvd_one common
  apply Int.dvd_of_dvd_mul_right_of_gcd_one (b := (r.c:ℤ)) _ copr
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hv
  obtain ⟨k,hk⟩ := ht
  refine ⟨(i:ℤ)*vp p r.a + (j+2*k:ℤ)*vp p (b r) - (i+k:ℤ)*vp p (A r)
          - (j:ℤ)*vp p r.v - (k:ℤ)*vp p (w r),?_⟩
  have row := product_row ord eqn p
  have hA : (A r:ℤ) = s*((i:ℤ)+k) := by unfold A; rw [hi,hk]; push_cast; ring
  have hB : (b r:ℤ) = s*((j:ℤ)+2*k) := by unfold b; rw [hj,hk]; push_cast; ring
  have hW : (w r:ℤ) = r.c+s*(k:ℤ) := by unfold w; rw [hk]; push_cast; ring
  have hI : (r.a:ℤ) = s*(i:ℤ) := by exact_mod_cast hi
  have hJ : (r.v:ℤ) = s*(j:ℤ) := by exact_mod_cast hj
  rw [hA,hB,hW,hI,hJ] at row
  linear_combination -row

theorem schrittteiler_hoehe {r : Raw} (ord : Ordered r) (prim : Primitive r)
    (eqn : EqualProduct r) {s : ℕ} (ha : s ∣ r.a) (hv : s ∣ r.v) (ht : s ∣ r.t) :
    2^s ≤ w r := by
  have hcw : r.c < w r := by unfold w; have := ord.1; omega
  have np : ¬ w r ∣ r.c := fun e => (not_le_of_gt hcw) (Nat.le_of_dvd ord.2.1 e)
  have nex : ∃ p, r.c.factorization p < (w r).factorization p := by
    by_contra! h
    exact np ((Nat.factorization_le_iff_dvd (by omega) ord.2.1.ne').mp h)
  obtain ⟨p,hp⟩ := nex
  have vd := schrittteiler ord prim eqn ha hv ht p
  unfold vp at vd
  have pos : 0 < (((w r).factorization p:ℕ):ℤ) - (r.c.factorization p:ℤ) := by omega
  have le := Int.le_of_dvd pos vd
  have pe : p.Prime := by
    by_contra hn
    rw [Nat.factorization_eq_zero_of_not_prime (w r) hn] at hp
    omega
  calc
    2^s ≤ p^s := Nat.pow_le_pow_left pe.two_le _
    _ ≤ p^((w r).factorization p) := Nat.pow_le_pow_right pe.pos (by omega)
    _ ≤ w r := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd _ _)

#print axioms schrittteiler
#print axioms schrittteiler_hoehe
end FuenfPopulation
