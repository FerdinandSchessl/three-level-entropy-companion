import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Raw counts, the common step, ordering and the entropy-product equation. -/
namespace Vierstern

structure Raw where
  a : ℕ
  v : ℕ
  c : ℕ
  t : ℕ

def A (r : Raw) := r.a+r.t
def b (r : Raw) := r.v+2*r.t
def w (r : Raw) := r.c+r.t
def Ordered (r : Raw) := 0 < r.t ∧ 0 < r.c ∧ w r < r.v ∧ b r < r.a
def Primitive (r : Raw) := Nat.gcd (Nat.gcd r.a (b r)) (Nat.gcd r.c r.t) = 1
def EqualProduct (r : Raw) :=
  r.a^r.a * (b r)^(b r) * r.c^r.c = (A r)^(A r) * r.v^r.v * (w r)^(w r)

structure Arms where
  x : Bool
  y : Bool
  z : Bool

def center (up : Bool) (lo hi : ℕ) := if up then hi else lo
def leaf (up : Bool) (lo hi : ℕ) := if up then lo else hi
def X (r : Raw) (s : Arms) := center s.x r.a (A r)
def Y (r : Raw) (s : Arms) := center s.y r.v (b r)
def Z (r : Raw) (s : Arms) := center s.z r.c (w r)
def Lx (r : Raw) (s : Arms) := leaf s.x r.a (A r)
def Ly (r : Raw) (s : Arms) := leaf s.y r.v (b r)
def Lz (r : Raw) (s : Arms) := leaf s.z r.c (w r)
def G (r : Raw) (s : Arms) := Nat.gcd (Nat.gcd (X r s) (Y r s)) (Z r s)

def vp (p n : ℕ) : ℤ := n.factorization p
def dx (r : Raw) (p : ℕ) : ℤ := vp p (A r) - vp p r.a
def dy (r : Raw) (p : ℕ) : ℤ := vp p r.v - vp p (b r)
def dz (r : Raw) (p : ℕ) : ℤ := vp p (w r) - vp p r.c

def Tangent (r : Raw) (x y z : ℤ) :=
  ∀ p : ℕ, dx r p*x + dy r p*y + dz r p*z = 0

theorem range_counts {r : Raw} (ord : Ordered r) : 0 < r.a ∧ 0 < r.v ∧
    0 < r.c ∧ 0 < A r ∧ 0 < b r ∧ 0 < w r ∧ 3*r.t < r.a ∧
    b r ≤ A r ∧ w r ≤ A r ∧ r.a ≤ A r ∧ r.v ≤ A r ∧ r.c ≤ A r := by
  unfold Ordered A b w at *
  omega

theorem center_leaf_range {r : Raw} (ord : Ordered r) (s : Arms) :
    0 < X r s ∧ 0 < Y r s ∧ 0 < Z r s ∧ 0 < Lx r s ∧
    0 < Ly r s ∧ 0 < Lz r s ∧ 3*A r < 4*X r s := by
  have h := range_counts ord
  rcases s with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;>
    simp only [X,Y,Z,Lx,Ly,Lz,center,leaf,Bool.false_eq_true,↓reduceIte] <;>
    unfold A at * <;> omega

theorem product_row {r : Raw} (ord : Ordered r) (eq : EqualProduct r) (p : ℕ) :
    (r.a:ℤ)*vp p r.a + (b r:ℤ)*vp p (b r) + (r.c:ℤ)*vp p r.c =
    (A r:ℤ)*vp p (A r) + (r.v:ℤ)*vp p r.v + (w r:ℤ)*vp p (w r) := by
  obtain ⟨ha,hv,hc,hA,hb,hw,_⟩ := range_counts ord
  have h := congrArg (fun n : ℕ => n.factorization p) eq
  unfold EqualProduct at eq
  change Nat.factorization (_ * _ * _) p = Nat.factorization (_ * _ * _) p at h
  simp only [Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ ha.ne') (pow_ne_zero _ hb.ne'))
      (pow_ne_zero _ hc.ne'), Nat.factorization_mul (pow_ne_zero _ ha.ne') (pow_ne_zero _ hb.ne'),
    Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ hA.ne') (pow_ne_zero _ hv.ne'))
      (pow_ne_zero _ hw.ne'), Nat.factorization_mul (pow_ne_zero _ hA.ne') (pow_ne_zero _ hv.ne'),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h
  unfold vp
  exact_mod_cast h

theorem arm_freeze (p lo t : ℕ) (up : Bool) :
    ((lo+t:ℕ):ℤ) * vp p (lo+t) - (lo:ℤ)*vp p lo -
    (center up lo (lo+t):ℤ)*(vp p (lo+t)-vp p lo) =
    (t:ℤ)*vp p (leaf up lo (lo+t)) := by
  cases up <;> simp [center,leaf] <;> ring

theorem leaves_geometric {r : Raw} (s : Arms) (ord : Ordered r) (eq : EqualProduct r)
    (tan : Tangent r (X r s) (Y r s) (Z r s)) :
    Lx r s * Lz r s = (Ly r s)^2 := by
  obtain ⟨_,_,_,hx,hy,hz,_⟩ := center_leaf_range ord s
  apply Nat.eq_of_factorization_eq (mul_pos hx hz).ne' (pow_pos hy 2).ne'
  intro p
  have x := arm_freeze p r.a r.t s.x
  have y := arm_freeze p r.v (2*r.t) s.y
  have z := arm_freeze p r.c r.t s.z
  change _ - (X r s:ℤ) * _ = (r.t:ℤ)*vp p (Lx r s) at x
  change _ - (Y r s:ℤ) * _ = ((2*r.t:ℕ):ℤ)*vp p (Ly r s) at y
  change _ - (Z r s:ℤ) * _ = (r.t:ℤ)*vp p (Lz r s) at z
  change (A r:ℤ)*vp p (A r) - _ - (X r s:ℤ)*dx r p = _ at x
  change (b r:ℤ)*vp p (b r) - _ - (Y r s:ℤ)*(vp p (b r)-vp p r.v) = _ at y
  change (w r:ℤ)*vp p (w r) - _ - (Z r s:ℤ)*dz r p = _ at z
  have zero := tan p
  have balance := product_row ord eq p
  have zy : vp p (b r)-vp p r.v = -dy r p := by unfold dy; ring
  rw [zy, Nat.cast_mul, Nat.cast_ofNat] at y
  have productZero : (r.t:ℤ)*(vp p (Lx r s) + vp p (Lz r s) - 2*vp p (Ly r s)) = 0 := by
    linear_combination -x + y - z - balance - zero
  have ht : (r.t:ℤ) ≠ 0 := by exact_mod_cast ord.1.ne'
  have factors := (mul_eq_zero.mp productZero).resolve_left ht
  rw [Nat.factorization_mul hx.ne' hz.ne', Nat.factorization_pow, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul]
  unfold vp at factors
  omega

end Vierstern
