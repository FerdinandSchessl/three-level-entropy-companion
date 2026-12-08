import SternRoh
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! The local six-class height bound. -/
namespace SchrittHoehe
open Vierstern

theorem maximalteiler {r : Raw} (o : Ordered r) (ent : EqualProduct r) :
    A r ∣ Nat.gcd (A r) r.a * Nat.gcd (A r) (b r) * Nat.gcd (A r) r.c := by
  obtain ⟨ha,hv,hc,hA,hb,hw,_,lb,_,la,_,lc⟩ := range_counts o
  have g1 : 0<Nat.gcd (A r) r.a := Nat.gcd_pos_of_pos_left _ hA
  have g2 : 0<Nat.gcd (A r) (b r) := Nat.gcd_pos_of_pos_left _ hA
  have g3 : 0<Nat.gcd (A r) r.c := Nat.gcd_pos_of_pos_left _ hA
  apply (Nat.factorization_le_iff_dvd hA.ne' (Nat.mul_pos (Nat.mul_pos g1 g2) g3).ne').mp
  intro p
  have row := product_row o ent p
  unfold vp at row
  have natrow : r.a*r.a.factorization p + b r*(b r).factorization p + r.c*r.c.factorization p =
        A r*(A r).factorization p + r.v*r.v.factorization p + w r*(w r).factorization p := by
    exact_mod_cast row
  have upper : A r*(A r).factorization p ≤
       A r*(r.a.factorization p+(b r).factorization p+r.c.factorization p) := calc
    _ ≤ r.a*r.a.factorization p + b r*(b r).factorization p + r.c*r.c.factorization p := by omega
    _ ≤ A r*r.a.factorization p + A r*(b r).factorization p + A r*r.c.factorization p :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ la) (Nat.mul_le_mul_right _ lb))
        (Nat.mul_le_mul_right _ lc)
    _ = _ := by ring
  have bound := Nat.le_of_mul_le_mul_left upper hA
  simp only [Nat.factorization_mul (Nat.mul_pos g1 g2).ne' g3.ne',Nat.factorization_mul g1.ne' g2.ne',
    Finsupp.add_apply,Nat.factorization_gcd hA.ne' ha.ne',Nat.factorization_gcd hA.ne' hb.ne',
    Nat.factorization_gcd hA.ne' hc.ne',Finsupp.inf_apply]
  omega

private theorem wachstum {b : ℕ} (big : 42≤b) : (8*b^2)^3 < 2^b := by
  induction b,big using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have step : (8*(k+1)^2)^3 ≤ 2*((8*k^2)^3) := by
      obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hk
      ring_nf
      omega
    calc (8*(k+1)^2)^3 ≤ 2*((8*k^2)^3) := step
      _ < 2*(2^k) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2^(k+1) := by rw [pow_succ]; ring

theorem rohhoehe_scharf {r : Raw} (o : Ordered r) (ent : EqualProduct r)
    (ha : Nat.gcd (A r) r.a ≤ 8*(Nat.log 2 (A r))^2)
    (hb : Nat.gcd (A r) (b r) ≤ 8*(Nat.log 2 (A r))^2)
    (hc : Nat.gcd (A r) r.c ≤ 8*(Nat.log 2 (A r))^2) :
    Nat.log 2 (A r)≤41 ∧ A r<2^42 := by
  let B:=Nat.log 2 (A r)
  let C:=8*B^2
  have ap := (range_counts o).2.2.2.1
  have pos : 0<Nat.gcd (A r) r.a * Nat.gcd (A r) (b r) * Nat.gcd (A r) r.c :=
    Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ ap) (Nat.gcd_pos_of_pos_left _ ap))
      (Nat.gcd_pos_of_pos_left _ ap)
  have bound : A r≤C^3 := calc
    _ ≤ _ := Nat.le_of_dvd pos (maximalteiler o ent)
    _ ≤ C*C*C := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    _ = _ := by ring
  have exp : 2^B ≤ A r := Nat.pow_log_le_self _ ap.ne'
  have small : B≤41 := by
    by_contra! h
    exact (Nat.not_lt_of_ge (exp.trans bound)) (wachstum h)
  exact ⟨small,(Nat.lt_pow_succ_log_self (by decide : 1<2) (A r)).trans_le
    (Nat.pow_le_pow_right (by decide) (by change B+1≤42; omega))⟩

theorem rohhoehe {r : Raw} (o : Ordered r) (ent : EqualProduct r)
    (ha : Nat.gcd (A r) r.a ≤ 8*(Nat.log 2 (A r))^2)
    (hb : Nat.gcd (A r) (b r) ≤ 8*(Nat.log 2 (A r))^2)
    (hc : Nat.gcd (A r) r.c ≤ 8*(Nat.log 2 (A r))^2) : A r<2^131 :=
   (rohhoehe_scharf o ent ha hb hc).2.trans_le (by decide)

#print axioms maximalteiler
#print axioms rohhoehe_scharf
#print axioms rohhoehe
end SchrittHoehe
