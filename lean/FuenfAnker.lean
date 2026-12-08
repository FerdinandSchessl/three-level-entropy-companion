import PfadKlassen
import Mathlib.Algebra.BigOperators.Fin

/-! Anchor identities for an edge component. -/
namespace FuenfAnker

open Vierstern Vierstern.Pfad Matrix

def selected (r : Raw) (s : Axis → Bool) (i : Axis) : ℕ :=
  rawValue r ⟨i, s i⟩

def opposite (r : Raw) (s : Axis → Bool) (i : Axis) : ℕ :=
  rawValue r ⟨i, !(s i)⟩

def diff (r : Raw) (p : ℕ) : Axis → ℤ := ![dx r p, dy r p, dz r p]

def leafRow (r : Raw) (s : Axis → Bool) (p : ℕ) : ℤ :=
  vp p (opposite r s 0) - 2 * vp p (opposite r s 1) + vp p (opposite r s 2)

theorem select_eq (r : Raw) (s : Axis → Bool) (i : Axis) :
    selected r s i = center (s i) (rawValue r ⟨i,false⟩) (rawValue r ⟨i,true⟩) := by
  cases b : s i <;> simp [selected,center,b]

theorem opposite_eq (r : Raw) (s : Axis → Bool) (i : Axis) :
    opposite r s i = leaf (s i) (rawValue r ⟨i,false⟩) (rawValue r ⟨i,true⟩) := by
  cases b : s i <;> simp [opposite,leaf,b]

theorem raw_anchor {r : Raw} (ord : Ordered r) (eq : EqualProduct r)
    (s : Axis → Bool) (p : ℕ) :
    (r.t:ℤ) * leafRow r s p + ∑ i, (selected r s i:ℤ) * diff r p i = 0 := by
  have x := arm_freeze p r.a r.t (s 0)
  have y := arm_freeze p r.v (2*r.t) (s 1)
  have z := arm_freeze p r.c r.t (s 2)
  change (A r:ℤ)*vp p (A r) - _ - (center (s 0) r.a (A r):ℤ)*_ = _ at x
  change (b r:ℤ)*vp p (b r) - _ - (center (s 1) r.v (b r):ℤ)*_ = _ at y
  change (w r:ℤ)*vp p (w r) - _ - (center (s 2) r.c (w r):ℤ)*_ = _ at z
  rw [Nat.cast_mul,Nat.cast_ofNat] at y
  simp [Fin.sum_univ_three,leafRow,select_eq,opposite_eq,rawValue,diff,dx,dy,dz]
  have h := product_row ord eq p
  unfold A b w at *
  linear_combination -x + y - z - h

private theorem row_not_identically_zero {r : Raw} (ord : Ordered r) (i : Axis) :
    ∃ p, diff r p i ≠ 0 := by
  obtain ⟨ha,hv,hc,hA,hb,hw,_⟩ := range_counts ord
  by_contra! all
  fin_cases i
  · have bad : A r = r.a := Nat.eq_of_factorization_eq hA.ne' ha.ne' fun p => by
      have h : vp p (A r) - vp p r.a = 0 := all p
      unfold vp at h
      exact_mod_cast sub_eq_zero.mp h
    unfold A at bad
    have ht := ord.1
    omega
  · have bad : r.v = b r := Nat.eq_of_factorization_eq hv.ne' hb.ne' fun p => by
      have h : vp p r.v - vp p (b r) = 0 := all p
      unfold vp at h
      exact_mod_cast sub_eq_zero.mp h
    unfold b at bad
    have ht := ord.1
    omega
  · have bad : w r = r.c := Nat.eq_of_factorization_eq hw.ne' hc.ne' fun p => by
      have h : vp p (w r) - vp p r.c = 0 := all p
      unfold vp at h
      exact_mod_cast sub_eq_zero.mp h
    unfold w at bad
    have ht := ord.1
    omega

private theorem tangent_perm {r : Raw} {p q : ℕ} (rank : RankTwo r p q)
    (a : Equiv.Perm Axis) (l : ℕ) :
    diff r l (a 0)*T r p q (a 0) + diff r l (a 1)*T r p q (a 1) +
      diff r l (a 2)*T r p q (a 2) = 0 := by
  have h := Equiv.sum_comp a (fun i => diff r l i * T r p q i)
  simp only [Fin.sum_univ_three] at h
  exact h.trans (rank.determinants l)

theorem joined_slope_ne_zero {r : Raw} {p q : ℕ}
    (ord : Ordered r) (eq : EqualProduct r) (rank : RankTwo r p q)
    (a : Equiv.Perm Axis) (s : Axis → Bool)
    (join : SameClass r ⟨a 0,s (a 0)⟩ ⟨a 1,s (a 1)⟩) :
    T r p q (a 1) ≠ 0 := by
  obtain ⟨k,_,_,tan⟩ := class_on_raw_and_tangent ord eq rank join
  change (T r p q (a 0):ℚ) = k*(T r p q (a 1):ℚ) at tan
  intro h1
  have h0 : T r p q (a 0) = 0 := by simpa [h1] using tan
  obtain ⟨l,hd⟩ := row_not_identically_zero ord (a 2)
  have row := tangent_perm rank a l
  rw [h0,h1] at row
  simp only [mul_zero,add_zero,zero_add] at row
  have h2 := (mul_eq_zero.mp row).resolve_left hd
  have all (i : Axis) : T r p q i = 0 := by
    obtain ⟨j,rfl⟩ := a.surjective i
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
  rcases rank.nonzero with h | h | h
  · exact h (all 0)
  · exact h (all 1)
  · exact h (all 2)

theorem component_anchor {r : Raw} {p q : ℕ}
    (ord : Ordered r) (eq : EqualProduct r) (rank : RankTwo r p q)
    (a : Equiv.Perm Axis) (s : Axis → Bool)
    (join : SameClass r ⟨a 0,s (a 0)⟩ ⟨a 1,s (a 1)⟩) :
    ∃ Y : ℚ,
      (selected r s (a 0):ℚ) = Y * (T r p q (a 0):ℚ) ∧
      (selected r s (a 1):ℚ) = Y * (T r p q (a 1):ℚ) ∧
      ∀ l, (r.t:ℚ) * (leafRow r s l:ℚ) =
        (Y*(T r p q (a 2):ℚ) - selected r s (a 2)) * (diff r l (a 2):ℚ) := by
  have h1 : (T r p q (a 1):ℚ) ≠ 0 := by exact_mod_cast joined_slope_ne_zero ord eq rank a s join
  obtain ⟨k,_,hn,hs⟩ := class_on_raw_and_tangent ord eq rank join
  change (selected r s (a 0):ℚ) = k * (selected r s (a 1):ℚ) at hn
  change (T r p q (a 0):ℚ) = k * (T r p q (a 1):ℚ) at hs
  let Y := (selected r s (a 1):ℚ) / (T r p q (a 1):ℚ)
  have c1 : (selected r s (a 1):ℚ) = Y*(T r p q (a 1):ℚ) :=
    (div_mul_cancel₀ _ h1).symm
  have c0 : (selected r s (a 0):ℚ) = Y*(T r p q (a 0):ℚ) := by rw [hn,hs,c1]; ring
  refine ⟨Y,c0,c1,?_⟩
  intro l
  have raw := raw_anchor ord eq s l
  rw [← Equiv.sum_comp a (fun i => (selected r s i:ℤ) * diff r l i),Fin.sum_univ_three] at raw
  have hr : (r.t:ℚ) * (leafRow r s l:ℚ) +
      ((selected r s (a 0):ℚ) * (diff r l (a 0):ℚ) +
       (selected r s (a 1):ℚ) * (diff r l (a 1):ℚ) +
       (selected r s (a 2):ℚ) * (diff r l (a 2):ℚ)) = 0 := by exact_mod_cast raw
  rw [c0,c1] at hr
  have ht : (diff r l (a 0):ℚ) * (T r p q (a 0):ℚ) +
      (diff r l (a 1):ℚ) * (T r p q (a 1):ℚ) +
      (diff r l (a 2):ℚ) * (T r p q (a 2):ℚ) = 0 := by exact_mod_cast tangent_perm rank a l
  linear_combination hr - Y * ht

def middlePerm : Equiv.Perm Axis := Equiv.swap 1 2

private theorem mp0 : middlePerm 0 = 0 := by decide
private theorem mp1 : middlePerm 1 = 2 := by decide
private theorem mp2 : middlePerm 2 = 1 := by decide

theorem middle_anchor {r : Raw} {p q : ℕ}
    (ord : Ordered r) (eq : EqualProduct r) (rank : RankTwo r p q) (s : Axis → Bool)
    (join : SameClass r ⟨0,s 0⟩ ⟨2,s 2⟩) :
    ∃ Y : ℚ, (selected r s 0:ℚ) = Y * (tx r p q:ℚ) ∧
      (selected r s 2:ℚ) = Y * (tz r p q:ℚ) ∧
      ∀ l, (r.t:ℚ) * (leafRow r s l:ℚ) =
        (Y * (ty r p q:ℚ) - selected r s 1) * (dy r l:ℚ) := by
  have hj : SameClass r ⟨middlePerm 0,s (middlePerm 0)⟩ ⟨middlePerm 1,s (middlePerm 1)⟩ := by
    simpa only [mp0,mp1] using join
  simpa only [mp0,mp1,mp2,T,diff,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
    using component_anchor ord eq rank middlePerm s hj

theorem outer_leaf_sum {r : Raw} {p q l : ℕ}
    (ord : Ordered r) (eq : EqualProduct r) (rank : RankTwo r p q) (s : Axis → Bool)
    (join : SameClass r ⟨0,s 0⟩ ⟨2,s 2⟩) (unitRatio : vp l r.v = vp l (b r)) :
    vp l (opposite r s 0) + vp l (opposite r s 2) = 2 * vp l r.v := by
  obtain ⟨_,_,_,h⟩ := middle_anchor ord eq rank s join
  have hd : dy r l = 0 := sub_eq_zero.mpr unitRatio
  have ht : (r.t:ℚ) ≠ 0 := by exact_mod_cast ord.1.ne'
  have hz := h l
  rw [hd,Int.cast_zero,mul_zero] at hz
  have leaf : leafRow r s l = 0 := by exact_mod_cast (mul_eq_zero.mp hz).resolve_left ht
  have mid : vp l (opposite r s 1) = vp l r.v := by
    cases hs : s 1 <;> simp [opposite,rawValue,hs,unitRatio]
  unfold leafRow at leaf
  rw [mid] at leaf
  omega

theorem selected_middle_collapses {r : Raw} {p q l : ℕ}
    (ord : Ordered r) (eq : EqualProduct r) (rank : RankTwo r p q) (s : Axis → Bool)
    (join : SameClass r ⟨0,s 0⟩ ⟨2,s 2⟩) (leaf : leafRow r s l = 0)
    (unequal : dy r l ≠ 0) :
    SameClass r ⟨1,s 1⟩ ⟨0,s 0⟩ := by
  obtain ⟨Y,hx,_,h⟩ := middle_anchor ord eq rank s join
  have dzero := h l
  rw [leaf,Int.cast_zero,mul_zero] at dzero
  have dn : (dy r l:ℚ) ≠ 0 := by exact_mod_cast unequal
  have hy := sub_eq_zero.mp ((mul_eq_zero.mp dzero.symm).resolve_right dn)
  have xpos : (0:ℚ) < selected r s 0 := by exact_mod_cast raw_pos ord ⟨0,s 0⟩
  have ypos : (0:ℚ) < selected r s 1 := by exact_mod_cast raw_pos ord ⟨1,s 1⟩
  have txne : tx r p q ≠ 0 := by
    intro bad
    rw [bad,Int.cast_zero,mul_zero] at hx
    exact xpos.ne' hx
  apply class_from_raw_and_tangent ord eq txne (a := (selected r s 1:ℚ)/(selected r s 0:ℚ))
    (div_pos ypos xpos)
  · exact (div_mul_cancel₀ _ xpos.ne').symm
  · change (ty r p q:ℚ) = _ * (tx r p q:ℚ)
    field_simp
    rw [← hy,hx]
    ring

theorem vp_zero {p n : ℕ} (h : ¬p ∣ n) : vp p n = 0 := by
  unfold vp
  exact_mod_cast Nat.factorization_eq_zero_of_not_dvd h

theorem vp_pos {p n : ℕ} (prime : p.Prime) (hn : n ≠ 0) (h : p ∣ n) : 0 < vp p n := by
  unfold vp
  exact_mod_cast prime.factorization_pos_of_dvd hn h

theorem prime_cannot_divide_step_and_centers {r : Raw} {p q l : ℕ}
    (ord : Ordered r) (prim : Primitive r) (eq : EqualProduct r) (rank : RankTwo r p q)
    (s : Axis → Bool) (join : SameClass r ⟨0,s 0⟩ ⟨2,s 2⟩) (prime : l.Prime)
    (xc : l ∣ selected r s 0) (zc : l ∣ selected r s 2) :
    ¬l ∣ r.t := by
  intro ht
  have xboth : l ∣ r.a ∧ l ∣ A r := by
    cases h : s 0 <;> simp [selected,rawValue,h,A] at xc ⊢
    · exact ⟨xc,dvd_add xc ht⟩
    · exact ⟨(Nat.dvd_add_left ht).mp xc,xc⟩
  have zboth : l ∣ r.c ∧ l ∣ w r := by
    cases h : s 2 <;> simp [selected,rawValue,h,w] at zc ⊢
    · exact ⟨zc,dvd_add zc ht⟩
    · exact ⟨(Nat.dvd_add_left ht).mp zc,zc⟩
  have nb : ¬l ∣ b r := by
    intro lb
    have d := Nat.dvd_gcd (Nat.dvd_gcd xboth.1 lb) (Nat.dvd_gcd zboth.1 ht)
    rw [show Nat.gcd (Nat.gcd r.a (b r)) (Nat.gcd r.c r.t) = 1 from prim] at d
    exact prime.not_dvd_one d
  have nv : ¬l ∣ r.v := by
    intro lv
    exact nb (dvd_add lv (dvd_mul_of_dvd_right ht 2))
  have V := vp_zero nv
  have B := vp_zero nb
  have hsum := outer_leaf_sum ord eq rank s join (V.trans B.symm)
  have xop : l ∣ opposite r s 0 := by
    cases h : s 0 <;> simp [opposite,rawValue,h,xboth]
  have zop : l ∣ opposite r s 2 := by
    cases h : s 2 <;> simp [opposite,rawValue,h,zboth]
  have xv := vp_pos prime (raw_pos ord ⟨0,!(s 0)⟩).ne' xop
  have zv := vp_pos prime (raw_pos ord ⟨2,!(s 2)⟩).ne' zop
  change 0 < vp l (opposite r s 0) at xv
  change 0 < vp l (opposite r s 2) at zv
  omega

private def weightTwo (n : ℕ) : ℤ := (n:ℤ) * vp 2 n

theorem weight_two_mod_four (n : ℕ) :
    weightTwo n % 4 = if n % 4 = 2 then 2 else 0 := by
  by_cases h : n % 4 = 2
  · have ev : 2 ∣ n := by omega
    obtain ⟨u,hu⟩ := ev
    have un : u ≠ 0 := by omega
    have odd : ¬2 ∣ u := by omega
    have vu := Nat.factorization_eq_zero_of_not_dvd odd
    have v : vp 2 n = 1 := by
      unfold vp
      rw [hu,Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) un,Finsupp.add_apply,vu,add_zero]
      exact_mod_cast Nat.Prime.factorization_self (by decide : Nat.Prime 2)
    simp only [weightTwo,v,mul_one,if_pos h]
    exact_mod_cast h
  · rw [if_neg h]
    by_cases even : 2 ∣ n
    · have z : (n:ℤ) % 4 = 0 := by omega
      simp only [weightTwo,Int.mul_emod,z,zero_mul,Int.zero_emod]
    · simp [weightTwo,vp_zero even]

private theorem center_mult_four {u t : ℕ} (choice : Bool) (odd : ¬2 ∣ t)
    (hc : 4 ∣ center choice u (u+t)) :
    weightTwo u % 4 = 0 ∧ weightTwo (u+t) % 4 = 0 := by
  rw [weight_two_mod_four,weight_two_mod_four]
  cases choice <;> simp only [center,Bool.false_eq_true,↓reduceIte] at hc <;>
    constructor <;> split <;> omega

theorem even_middle_forbids_four {r : Raw} (ord : Ordered r) (eq : EqualProduct r)
    (s : Axis → Bool) (ht : ¬2 ∣ r.t) (hv : 2 ∣ r.v) :
    ¬(4 ∣ selected r s 0 ∧ 4 ∣ selected r s 2) := by
  rintro ⟨hX,hZ⟩
  rw [select_eq] at hX hZ
  have ⟨hx,hA⟩ := center_mult_four (s 0) ht hX
  have ⟨hc,hw⟩ := center_mult_four (s 2) ht hZ
  change weightTwo r.a % 4 = 0 at hx
  change weightTwo (A r) % 4 = 0 at hA
  change weightTwo r.c % 4 = 0 at hc
  change weightTwo (w r) % 4 = 0 at hw
  have P := product_row ord eq 2
  change weightTwo r.a + weightTwo (b r) + weightTwo r.c =
      weightTwo (A r) + weightTwo r.v + weightTwo (w r) at P
  have bmod := weight_two_mod_four (b r)
  have vmod := weight_two_mod_four r.v
  unfold b at bmod
  split at bmod <;> split at vmod <;> unfold b at * <;> omega

#print axioms component_anchor
#print axioms outer_leaf_sum
#print axioms selected_middle_collapses
#print axioms prime_cannot_divide_step_and_centers
#print axioms even_middle_forbids_four
end FuenfAnker
