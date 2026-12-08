import FuenfAnker
import Mathlib.Data.Nat.GCD.Basic

/-! Divisibility and local prime support on a central component. -/
namespace FuenfAnker
open Vierstern Vierstern.Pfad Matrix

def middle_separate (r : Raw) (s : Axis → Bool) : Prop :=
  ∀ j : Bool, ¬SameClass r ⟨1,j⟩ ⟨0,s 0⟩

private theorem other_not_dvd {p lo t : ℕ} (h : Bool)
    (hc : p ∣ center h lo (lo+t)) (nt : ¬p ∣ t) : ¬p ∣ leaf h lo (lo+t) := by
  cases h <;> simp only [center,leaf,Bool.false_eq_true,↓reduceIte] at hc ⊢
  · intro hi
    exact nt ((Nat.dvd_add_right hc).mp hi)
  · intro low
    exact nt ((Nat.dvd_add_right low).mp hc)

theorem center_prime_middle_iff {r : Raw} {p q l : ℕ}
    (ord : Ordered r) (prim : Primitive r) (eq : EqualProduct r) (rank : RankTwo r p q)
    (s : Axis → Bool) (join : SameClass r ⟨0,s 0⟩ ⟨2,s 2⟩) (sep : middle_separate r s)
    (prime : l.Prime) (xc : l ∣ selected r s 0) (zc : l ∣ selected r s 2) :
    (l ∣ r.v ↔ l ∣ b r) ∧ ¬l ∣ opposite r s 0 ∧ ¬l ∣ opposite r s 2 := by
  have nt := prime_cannot_divide_step_and_centers ord prim eq rank s join prime xc zc
  rw [select_eq] at xc zc
  have xleaf : ¬l ∣ opposite r s 0 := by rw [opposite_eq]; exact other_not_dvd _ xc nt
  have zleaf : ¬l ∣ opposite r s 2 := by rw [opposite_eq]; exact other_not_dvd _ zc nt
  refine ⟨?_,xleaf,zleaf⟩
  have collapse (j : Bool) (mid : vp l (rawValue r ⟨1,!j⟩) = 0) (nz : dy r l ≠ 0) : False := by
    let k : Axis → Bool := ![s 0,j,s 2]
    have joinK : SameClass r ⟨0,k 0⟩ ⟨2,k 2⟩ := join
    have z : leafRow r k l = 0 := by
      change vp l (opposite r s 0) - 2 * vp l (rawValue r ⟨1,!j⟩) + vp l (opposite r s 2) = 0
      rw [vp_zero xleaf,mid,vp_zero zleaf]
      decide
    exact sep j (selected_middle_collapses ord eq rank k joinK z nz)
  constructor
  · intro low
    by_contra high
    have yn := vp_zero high
    have yp := vp_pos prime (raw_pos ord ⟨1,false⟩).ne' low
    apply collapse false yn
    change vp l r.v - vp l (b r) ≠ 0
    change 0 < vp l r.v at yp
    omega
  · intro high
    by_contra low
    have yn := vp_zero low
    have yp := vp_pos prime (raw_pos ord ⟨1,true⟩).ne' high
    apply collapse true yn
    change vp l r.v - vp l (b r) ≠ 0
    change 0 < vp l (b r) at yp
    omega

private theorem dx_at_center {r : Raw} (s : Axis → Bool) (l : ℕ)
    (hu : ¬l ∣ opposite r s 0) :
    dx r l = if s 0 then vp l (selected r s 0) else -vp l (selected r s 0) := by
  have hz := vp_zero hu
  cases k : s 0 <;> simp [dx,selected,opposite,rawValue,k] at hz ⊢ <;> rw [hz]

private theorem dz_at_center {r : Raw} (s : Axis → Bool) (l : ℕ)
    (hu : ¬l ∣ opposite r s 2) :
    dz r l = if s 2 then vp l (selected r s 2) else -vp l (selected r s 2) := by
  have hz := vp_zero hu
  cases k : s 2 <;> simp [dz,selected,opposite,rawValue,k] at hz ⊢ <;> rw [hz]

theorem ordinary_center_prime {r : Raw} {p q l : ℕ}
    (ord : Ordered r) (prim : Primitive r) (eq : EqualProduct r) (rank : RankTwo r p q)
    (s : Axis → Bool) (join : SameClass r ⟨0,s 0⟩ ⟨2,s 2⟩) (sep : middle_separate r s)
    (prime : l.Prime) (xc : l ∣ selected r s 0) (zc : l ∣ selected r s 2)
    (ordinary : ¬l ∣ r.v) :
    s 0 ≠ s 2 ∧
       selected r s 0 * (selected r s 0).factorization l =
       selected r s 2 * (selected r s 2).factorization l := by
  obtain ⟨both,hx,hz⟩ := center_prime_middle_iff ord prim eq rank s join sep prime xc zc
  have dyz : dy r l = 0 := by
    unfold dy
    rw [vp_zero ordinary, vp_zero (fun h => ordinary (both.mpr h))]
    decide
  obtain ⟨Y,cx,cz,_⟩ := middle_anchor ord eq rank s join
  have tan := rank.determinants l
  rw [dyz,zero_mul,add_zero] at tan
  have tanQ : (dx r l:ℚ)*(tx r p q:ℚ) + (dz r l:ℚ)*(tz r p q:ℚ)=0 := by exact_mod_cast tan
  have wQ : (selected r s 0:ℚ)*(dx r l:ℚ) + (selected r s 2:ℚ)*(dz r l:ℚ)=0 := by
    rw [cx,cz]
    linear_combination Y * tanQ
  have bal : (selected r s 0:ℤ)*dx r l + (selected r s 2:ℤ)*dz r l=0 := by exact_mod_cast wQ
  rw [dx_at_center s l hx,dz_at_center s l hz] at bal
  have xv := vp_pos prime (raw_pos ord ⟨0,s 0⟩).ne' xc
  have zv := vp_pos prime (raw_pos ord ⟨2,s 2⟩).ne' zc
  change 0 < vp l (selected r s 0) at xv
  change 0 < vp l (selected r s 2) at zv
  have xp : (0:ℤ) < selected r s 0 := by exact_mod_cast raw_pos ord ⟨0,s 0⟩
  have zp : (0:ℤ) < selected r s 2 := by exact_mod_cast raw_pos ord ⟨2,s 2⟩
  have A := mul_pos xp xv
  have B := mul_pos zp zv
  have Z : s 0 ≠ s 2 ∧ (selected r s 0:ℤ)*vp l (selected r s 0) =
      (selected r s 2:ℤ)*vp l (selected r s 2) := by
    cases h : s 0 <;> cases k : s 2 <;> simp only [h,k,Bool.false_eq_true,↓reduceIte,mul_neg] at bal ⊢
    · omega
    · exact ⟨by decide,by omega⟩
    · exact ⟨by decide,by omega⟩
    · omega
  unfold vp at Z
  exact ⟨Z.1, by exact_mod_cast Z.2⟩

theorem exceptional_center_prime {r : Raw} {p q l : ℕ}
    (ord : Ordered r) (prim : Primitive r) (eq : EqualProduct r) (rank : RankTwo r p q)
    (s : Axis → Bool) (join : SameClass r ⟨0,s 0⟩ ⟨2,s 2⟩) (sep : middle_separate r s)
    (prime : l.Prime) (xc : l ∣ selected r s 0) (zc : l ∣ selected r s 2)
    (ev : l ∣ r.v) :
    l = 2 ∧ ¬(4 ∣ selected r s 0 ∧ 4 ∣ selected r s 2) := by
  have both := (center_prime_middle_iff ord prim eq rank s join sep prime xc zc).1
  have nt := prime_cannot_divide_step_and_centers ord prim eq rank s join prime xc zc
  have step2 : l ∣ 2*r.t := (Nat.dvd_add_right ev).mp (both.mp ev)
  have h2 : l = 2 := (Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 2)).mp
    ((prime.dvd_mul.mp step2).resolve_right nt)
  exact ⟨h2,even_middle_forbids_four ord eq s (h2 ▸ nt) (h2 ▸ ev)⟩

#print axioms ordinary_center_prime
#print axioms exceptional_center_prime
end FuenfAnker
