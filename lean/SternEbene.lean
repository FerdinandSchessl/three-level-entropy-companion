import SternRoh

/-! Weighted prime rows and their common kernel. -/
namespace Vierstern

def tx (r : Raw) (p q : ℕ) : ℤ := dy r p * dz r q - dz r p * dy r q
def ty (r : Raw) (p q : ℕ) : ℤ := dz r p * dx r q - dx r p * dz r q
def tz (r : Raw) (p q : ℕ) : ℤ := dx r p * dy r q - dy r p * dx r q

structure RankTwo (r : Raw) (p q : ℕ) : Prop where
  prime_p : p.Prime
  prime_q : q.Prime
  nonzero : tx r p q ≠ 0 ∨ ty r p q ≠ 0 ∨ tz r p q ≠ 0
  determinants : Tangent r (tx r p q) (ty r p q) (tz r p q)

def InPlane (r : Raw) (x y z h : ℚ) :=
  ∀ p, (x+h)*(vp p (A r):ℚ) - x*(vp p r.a:ℚ) -
    (y+2*h)*(vp p (b r):ℚ) + y*(vp p r.v:ℚ) +
    (z+h)*(vp p (w r):ℚ) - z*(vp p r.c:ℚ) = 0

def chooseQ (up : Bool) (lo hi : ℚ) := if up then hi else lo

def CentralClass (r : Raw) (s : Arms) :=
  ∃ u v : ℚ, 0 < u ∧ 0 < v ∧ ∀ x y z h, InPlane r x y z h →
    chooseQ s.y y (y+2*h) = u*chooseQ s.x x (x+h) ∧
    chooseQ s.z z (z+h) = v*chooseQ s.x x (x+h)

theorem raw_in_plane {r : Raw} (ord : Ordered r) (eq : EqualProduct r) :
    InPlane r r.a r.v r.c r.t := by
  intro p
  have bal := product_row ord eq p
  have bal' : (r.a:ℚ)*vp p r.a + (b r:ℚ)*vp p (b r) + (r.c:ℚ)*vp p r.c =
      (A r:ℚ)*vp p (A r) + (r.v:ℚ)*vp p r.v + (w r:ℚ)*vp p (w r) := by exact_mod_cast bal
  unfold A b w at bal' ⊢
  push_cast at bal'
  linear_combination -bal'

theorem tangent_in_plane {r : Raw} {i j k : ℤ} (tan : Tangent r i j k) :
    InPlane r i j k 0 := by
  intro p
  have h : (dx r p:ℚ)*i + (dy r p:ℚ)*j + (dz r p:ℚ)*k = 0 := by exact_mod_cast tan p
  simp only [dx,dy,dz,Int.cast_sub] at h
  linear_combination h

private theorem chooseQ_cast (up : Bool) (lo hi : ℕ) :
    chooseQ up (lo:ℚ) hi = (center up lo hi:ℚ) := by cases up <;> rfl

theorem tangent_proportions {r : Raw} {s : Arms} {p q : ℕ}
    (ord : Ordered r) (eq : EqualProduct r) (rank : RankTwo r p q) (cls : CentralClass r s) :
    tx r p q ≠ 0 ∧
    tx r p q*(Y r s:ℤ) = ty r p q*(X r s:ℤ) ∧
    tx r p q*(Z r s:ℤ) = tz r p q*(X r s:ℤ) := by
  obtain ⟨u,v,_,_,cl⟩ := cls
  have ⟨cy,cz⟩ := cl _ _ _ _ (raw_in_plane ord eq)
  have ⟨ty',tz'⟩ := cl _ _ _ _ (tangent_in_plane rank.determinants)
  simp only [mul_zero, add_zero, chooseQ, ite_self] at ty' tz'
  have ax : chooseQ s.x (r.a:ℚ) ((r.a:ℚ)+r.t) = (X r s:ℚ) := by
    simpa only [X,A,Nat.cast_add] using chooseQ_cast s.x r.a (A r)
  have ay : chooseQ s.y (r.v:ℚ) ((r.v:ℚ)+2*r.t) = (Y r s:ℚ) := by
    simpa only [Y,b,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using chooseQ_cast s.y r.v (b r)
  have az : chooseQ s.z (r.c:ℚ) ((r.c:ℚ)+r.t) = (Z r s:ℚ) := by
    simpa only [Z,w,Nat.cast_add] using chooseQ_cast s.z r.c (w r)
  rw [ax,ay] at cy
  rw [ax,az] at cz
  refine ⟨?_, ?_, ?_⟩
  · intro h
    simp only [h,Int.cast_zero,mul_zero,Int.cast_eq_zero] at ty' tz'
    rcases rank.nonzero with key | key | key <;> contradiction
  · have hh : (tx r p q:ℚ)*(Y r s:ℚ) = (ty r p q:ℚ)*(X r s:ℚ) := by rw [cy,ty']; ring
    exact_mod_cast hh
  · have hh : (tx r p q:ℚ)*(Z r s:ℚ) = (tz r p q:ℚ)*(X r s:ℚ) := by rw [cz,tz']; ring
    exact_mod_cast hh

theorem center_tangent {r : Raw} {s : Arms} {p q : ℕ}
    (ord : Ordered r) (eq : EqualProduct r) (rank : RankTwo r p q) (cls : CentralClass r s) :
    Tangent r (X r s) (Y r s) (Z r s) := by
  obtain ⟨hne,hy,hz⟩ := tangent_proportions ord eq rank cls
  intro l
  have zero : tx r p q * (dx r l*(X r s:ℤ)+dy r l*(Y r s:ℤ)+dz r l*(Z r s:ℤ)) = 0 := by
    linear_combination dy r l*hy + dz r l*hz + (X r s:ℤ)*rank.determinants l
  exact (mul_eq_zero.mp zero).resolve_left hne

end Vierstern
