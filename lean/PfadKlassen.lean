import SternEbene
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp

/-! Endpoint forms and their classes up to positive proportionality. -/
namespace Vierstern.Pfad

open Matrix
open scoped Matrix
abbrev Axis := Fin 3
structure Endpoint where
  axis : Axis
  high : Bool

def μ : Axis → ℕ := ![1,2,1]
def rawValue (r : Raw) (e : Endpoint) :=
  if e.high then ![A r,b r,w r] e.axis else ![r.a,r.v,r.c] e.axis

def eval (e : Endpoint) (x y z h : ℚ) :=
  ![x,y,z] e.axis + (if e.high then (μ e.axis:ℚ) else 0)*h

def T (r : Raw) (p q : ℕ) : Axis → ℤ := ![tx r p q,ty r p q,tz r p q]

def SameClass (r : Raw) (e f : Endpoint) :=
  ∃ u : ℚ, 0 < u ∧ ∀ x y z h, InPlane r x y z h → eval e x y z h = u*eval f x y z h

theorem eval_raw (r : Raw) (e : Endpoint) :
    eval e r.a r.v r.c r.t = (rawValue r e:ℚ) := by
  obtain ⟨i,hi⟩ := e
  fin_cases i <;> cases hi <;> simp [eval,rawValue,μ,A,b,w]

theorem eval_tangent (r : Raw) (p q : ℕ) (e : Endpoint) :
    eval e (tx r p q) (ty r p q) (tz r p q) 0 = (T r p q e.axis:ℚ) := by
  obtain ⟨i,hi⟩ := e
  fin_cases i <;> simp [eval,T]

theorem raw_pos {r : Raw} (ord : Ordered r) (e : Endpoint) : 0 < rawValue r e := by
  have hh := range_counts ord
  obtain ⟨i,hi⟩ := e
  fin_cases i <;> cases hi <;> simp [rawValue] <;> omega

theorem class_on_raw_and_tangent {r : Raw} {p q : ℕ} {e f : Endpoint}
    (ord : Ordered r) (eq : EqualProduct r) (rank : RankTwo r p q) (cls : SameClass r e f) :
    ∃ u : ℚ, 0 < u ∧ (rawValue r e:ℚ) = u*(rawValue r f:ℚ) ∧
                        (T r p q e.axis:ℚ) = u*(T r p q f.axis:ℚ) := by
  obtain ⟨u,hu,prop⟩ := cls
  have hn := prop _ _ _ _ (raw_in_plane ord eq)
  have ht := prop _ _ _ _ (tangent_in_plane rank.determinants)
  rw [eval_raw,eval_raw] at hn
  rw [eval_tangent,eval_tangent] at ht
  exact ⟨u,hu,hn,ht⟩

structure Shape where
  axes : Equiv.Perm Axis
  forward : Axis → Bool

def start (s : Shape) (j : Axis) : Endpoint := ⟨s.axes j, !(s.forward j)⟩
def finish (s : Shape) (j : Axis) : Endpoint := ⟨s.axes j, s.forward j⟩
def repr (s : Shape) : Fin 4 → Endpoint := ![start s 0,finish s 0,finish s 1,finish s 2]

structure PathClasses (r : Raw) (s : Shape) : Prop where
  join01 : SameClass r (finish s 0) (start s 1)
  join12 : SameClass r (finish s 1) (start s 2)
  distinct : ∀ i j : Fin 4, i ≠ j → ¬SameClass r (repr s i) (repr s j)

theorem tangent_sign {r : Raw} {p q : ℕ} {s : Shape}
    (ord : Ordered r) (eq : EqualProduct r) (rank : RankTwo r p q) (cls : PathClasses r s) :
    (∀ i, 0 < T r p q i) ∨ (∀ i, T r p q i < 0) := by
  obtain ⟨u,hu,_,h01⟩ := class_on_raw_and_tangent ord eq rank cls.join01
  obtain ⟨v,hv,_,h12⟩ := class_on_raw_and_tangent ord eq rank cls.join12
  change (T r p q (s.axes 0):ℚ) = u*(T r p q (s.axes 1):ℚ) at h01
  change (T r p q (s.axes 1):ℚ) = v*(T r p q (s.axes 2):ℚ) at h12
  have surj (P : ℤ → Prop) (h0 : P (T r p q (s.axes 0))) (h1 : P (T r p q (s.axes 1)))
      (h2 : P (T r p q (s.axes 2))) : ∀ i, P (T r p q i) := by
    intro i
    obtain ⟨j,rfl⟩ := s.axes.surjective i
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
  have h0 : (T r p q (s.axes 0):ℚ) ≠ 0 := by
    intro zero
    have h1 : (T r p q (s.axes 1):ℚ) = 0 := (mul_eq_zero.mp (h01.symm.trans zero)).resolve_left hu.ne'
    have h2 : (T r p q (s.axes 2):ℚ) = 0 := (mul_eq_zero.mp (h12.symm.trans h1)).resolve_left hv.ne'
    have vanish := surj (· = 0) (by exact_mod_cast zero) (by exact_mod_cast h1) (by exact_mod_cast h2)
    rcases rank.nonzero with h | h | h
    · exact h (vanish 0)
    · exact h (vanish 1)
    · exact h (vanish 2)
  rcases lt_or_gt_of_ne h0 with hn | hp
  · right
    have h1 : (T r p q (s.axes 1):ℚ) < 0 := by
      by_contra! hh
      linarith [mul_nonneg hu.le hh]
    have h2 : (T r p q (s.axes 2):ℚ) < 0 := by
      by_contra! hh
      linarith [mul_nonneg hv.le hh]
    exact surj (· < 0) (by exact_mod_cast hn) (by exact_mod_cast h1) (by exact_mod_cast h2)
  · left
    have h1 : 0 < (T r p q (s.axes 1):ℚ) := (mul_pos_iff_of_pos_left hu).mp (h01 ▸ hp)
    have h2 : 0 < (T r p q (s.axes 2):ℚ) := (mul_pos_iff_of_pos_left hv).mp (h12 ▸ h1)
    exact surj (0 < ·) (by exact_mod_cast hp) (by exact_mod_cast h1) (by exact_mod_cast h2)

def primitiveSlope (S : Axis → ℕ) := Nat.gcd (Nat.gcd (S 0) (S 1)) (S 2) = 1

private theorem primitive_ray (U : Axis → ℕ) (positive : ∀ i, 0 < U i) :
    ∃ S : Axis → ℕ, (∀ i, 0 < S i) ∧ primitiveSlope S ∧
      ∃ g : ℕ, 0 < g ∧ ∀ i, U i = g*S i := by
  let g := Nat.gcd (Nat.gcd (U 0) (U 1)) (U 2)
  let S := fun i => U i / g
  have divs (i : Axis) : g ∣ U i := by
    fin_cases i
    · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    · exact Nat.gcd_dvd_right _ _
  have hg := Nat.pos_of_dvd_of_pos (divs 0) (positive 0)
  have h (i : Axis) : U i = g*S i := (Nat.mul_div_cancel' (divs i)).symm
  refine ⟨S,?_,?_,g,hg,h⟩
  · intro i
    exact Nat.div_pos (Nat.le_of_dvd (positive i) (divs i)) hg
  · apply Nat.eq_of_mul_eq_mul_left hg
    change g*Nat.gcd (Nat.gcd (S 0) (S 1)) (S 2) = g*1
    rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, ← h, ← h, ← h, mul_one]

theorem positive_primitive_tangent {r : Raw} {p q : ℕ} {s : Shape}
    (ord : Ordered r) (eq : EqualProduct r) (rank : RankTwo r p q) (cls : PathClasses r s) :
    ∃ S : Axis → ℕ, (∀ i, 0 < S i) ∧ primitiveSlope S ∧
      ∃ k : ℤ, k ≠ 0 ∧ ∀ i, T r p q i = k*(S i:ℤ) := by
  have sign := tangent_sign ord eq rank cls
  have nz (i : Axis) : T r p q i ≠ 0 := by rcases sign with h | h; exact (h i).ne'; exact (h i).ne
  obtain ⟨S,hs,prim,g,hg,h⟩ := primitive_ray (fun i => (T r p q i).natAbs)
    (fun i => Int.natAbs_pos.mpr (nz i))
  refine ⟨S,hs,prim,?_⟩
  have hh (i : Axis) : |T r p q i| = (g:ℤ)*(S i:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast h i
  rcases sign with pos | neg
  · exact ⟨g,by exact_mod_cast hg.ne',fun i => (abs_of_pos (pos i)).symm.trans (hh i)⟩
  · refine ⟨-(g:ℤ),by exact neg_ne_zero.mpr (by exact_mod_cast hg.ne'),?_⟩
    intro i
    have hi := hh i
    rw [abs_of_neg (neg i)] at hi
    linarith

def baseValue (r : Raw) : Axis → ℕ := ![r.a,r.v,r.c]

private theorem raw_formula (r : Raw) (e : Endpoint) :
    (rawValue r e:ℚ) = (baseValue r e.axis:ℚ) + (if e.high then (μ e.axis:ℚ) else 0)*r.t := by
  obtain ⟨i,k⟩ := e
  fin_cases i <;> cases k <;> simp [rawValue,baseValue,μ,A,b,w]

theorem evaluation_identity {r : Raw} {p q : ℕ} (ord : Ordered r) (eq : EqualProduct r)
    (x y z h : ℚ) (mem : InPlane r x y z h) (e : Endpoint) :
    (tx r p q:ℚ)*((r.t:ℚ)*eval e x y z h - h*(rawValue r e:ℚ)) =
    (T r p q e.axis:ℚ)*((r.t:ℚ)*x - h*(r.a:ℚ)) := by
  let u := (r.t:ℚ)*x-h*r.a
  let v := (r.t:ℚ)*y-h*r.v
  let m := (r.t:ℚ)*z-h*r.c
  have hom (l : ℕ) : (dx r l:ℚ)*u + (dy r l:ℚ)*v + (dz r l:ℚ)*m = 0 := by
    have hn := raw_in_plane ord eq l
    have hc := mem l
    simp only [u,v,m,dx,dy,dz,Int.cast_sub]
    linear_combination (r.t:ℚ)*hc - h*hn
  have relY : (tx r p q:ℚ)*v = (ty r p q:ℚ)*u := by
    simp only [tx,ty,Int.cast_sub,Int.cast_mul]
    linear_combination (dz r q:ℚ)*hom p - (dz r p:ℚ)*hom q
  have relZ : (tx r p q:ℚ)*m = (tz r p q:ℚ)*u := by
    simp only [tx,tz,Int.cast_sub,Int.cast_mul]
    linear_combination (dy r p:ℚ)*hom q - (dy r q:ℚ)*hom p
  have remove : (r.t:ℚ)*eval e x y z h - h*(rawValue r e:ℚ) =
      (r.t:ℚ)*![x,y,z] e.axis-h*(baseValue r e.axis:ℚ) := by rw [eval,raw_formula]; ring
  rw [remove]
  obtain ⟨i,k⟩ := e
  fin_cases i
  · rfl
  · exact relY
  · exact relZ

theorem class_from_raw_and_tangent {r : Raw} {p q : ℕ} {e f : Endpoint} {a : ℚ}
    (ord : Ordered r) (eq : EqualProduct r) (hnz : tx r p q ≠ 0) (ha : 0 < a)
    (raw : (rawValue r e:ℚ) = a*(rawValue r f:ℚ))
    (tan : (T r p q e.axis:ℚ) = a*(T r p q f.axis:ℚ)) : SameClass r e f := by
  refine ⟨a,ha,?_⟩
  intro x y z h mem
  have eh := evaluation_identity (p := p) (q := q) ord eq x y z h mem e
  have fh := evaluation_identity (p := p) (q := q) ord eq x y z h mem f
  rw [raw,tan] at eh
  have vanish : ((tx r p q:ℚ)*(r.t:ℚ))*(eval e x y z h-a*eval f x y z h) = 0 := by
    linear_combination eh - a*fh
  have tn : (r.t:ℚ) ≠ 0 := by exact_mod_cast ord.1.ne'
  have xn : (tx r p q:ℚ) ≠ 0 := by exact_mod_cast hnz
  exact sub_eq_zero.mp ((mul_eq_zero.mp vanish).resolve_left (mul_ne_zero xn tn))

def potential (r : Raw) (S : Axis → ℕ) (e : Endpoint) : ℚ := (rawValue r e:ℚ)/(S e.axis:ℚ)

theorem class_iff_potential {r : Raw} {p q : ℕ} {S : Axis → ℕ} {k : ℤ}
    (ord : Ordered r) (eq : EqualProduct r) (rank : RankTwo r p q)
    (pos : ∀ i, 0 < S i) (kn : k ≠ 0) (scale : ∀ i, T r p q i = k*(S i:ℤ))
    (e f : Endpoint) : SameClass r e f ↔ potential r S e = potential r S f := by
  have se : (0:ℚ) < S e.axis := by exact_mod_cast pos _
  have sf : (0:ℚ) < S f.axis := by exact_mod_cast pos _
  have kk : (k:ℚ) ≠ 0 := by exact_mod_cast kn
  have scales (i : Axis) : (T r p q i:ℚ) = (k:ℚ)*(S i:ℚ) := by exact_mod_cast scale i
  constructor
  · intro cls
    obtain ⟨a,_,raw,tan⟩ := class_on_raw_and_tangent ord eq rank cls
    rw [scales,scales] at tan
    have sk : (S e.axis:ℚ) = a*(S f.axis:ℚ) := by
      apply mul_left_cancel₀ kk
      linear_combination tan
    apply (div_eq_div_iff se.ne' sf.ne').mpr
    rw [raw,sk]
    ring
  · intro hp
    have xn : tx r p q ≠ 0 := by
      change T r p q 0 ≠ 0
      rw [scale]
      apply mul_ne_zero kn
      exact_mod_cast (pos 0).ne'
    apply class_from_raw_and_tangent ord eq xn (div_pos se sf) (a := (S e.axis:ℚ)/(S f.axis:ℚ))
    · change _ / _ = _ / _ at hp
      have cr := (div_eq_div_iff se.ne' sf.ne').mp hp
      field_simp
      linear_combination cr
    · rw [scales,scales]
      field_simp

structure PathData (r : Raw) (s : Shape) (S : Axis → ℕ) : Prop where
  positive : ∀ i, 0 < S i
  primitive : primitiveSlope S
  direction : Tangent r (S 0) (S 1) (S 2)
  cross01 : rawValue r (finish s 0)*S (s.axes 1) = rawValue r (start s 1)*S (s.axes 0)
  cross12 : rawValue r (finish s 1)*S (s.axes 2) = rawValue r (start s 2)*S (s.axes 1)
  positive_nodes : ∀ j, 0 < potential r S (repr s j)
  distinct_nodes : ∀ i j : Fin 4, i ≠ j → potential r S (repr s i) ≠ potential r S (repr s j)

theorem exists_path_data {r : Raw} {p q : ℕ} {s : Shape}
    (ord : Ordered r) (eq : EqualProduct r) (rank : RankTwo r p q) (cls : PathClasses r s) :
    ∃ S : Axis → ℕ, PathData r s S := by
  obtain ⟨S,pos,prim,k,kn,scale⟩ := positive_primitive_tangent ord eq rank cls
  have iffClass := class_iff_potential ord eq rank pos kn scale
  have cross (e f : Endpoint) (h : SameClass r e f) :
      rawValue r e*S f.axis = rawValue r f*S e.axis := by
    have hp := (iffClass e f).mp h
    have ee : (S e.axis:ℚ) ≠ 0 := by exact_mod_cast (pos _).ne'
    have ff : (S f.axis:ℚ) ≠ 0 := by exact_mod_cast (pos _).ne'
    exact_mod_cast (div_eq_div_iff ee ff).mp hp
  refine ⟨S,pos,prim,?_,cross _ _ cls.join01,cross _ _ cls.join12,?_,?_⟩
  · intro l
    have h := rank.determinants l
    change dx r l*T r p q 0 + dy r l*T r p q 1 + dz r l*T r p q 2 = 0 at h
    simp only [scale] at h
    have van : k*(dx r l*(S 0:ℤ) + dy r l*(S 1:ℤ) + dz r l*(S 2:ℤ)) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp van).resolve_left kn
  · intro j
    apply div_pos <;> exact_mod_cast (by first | exact raw_pos ord _ | exact pos _)
  · intro i j hij h
    exact cls.distinct i j hij ((iffClass _ _).mpr h)

end Vierstern.Pfad
