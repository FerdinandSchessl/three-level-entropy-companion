import PfadKlassen
import Mathlib.Tactic

/-! Endpoint classes and linear independence of coordinate forms. -/
namespace ZweiFormen
open Vierstern Vierstern.Pfad

theorem unabhaengig {r : Raw} {e f : Endpoint} {U V : ℤ}
    (o : Ordered r) (ent : EqualProduct r) (verschieden : ¬ SameClass r e f)
    (reihe : ∀ x y z h : ℚ, InPlane r x y z h →
       (U:ℚ)*eval e x y z h+(V:ℚ)*eval f x y z h=0) : U=0 ∧ V=0 := by
  have ep : (0:ℚ)<rawValue r e := by exact_mod_cast raw_pos o e
  have fp : (0:ℚ)<rawValue r f := by exact_mod_cast raw_pos o f
  have basis := reihe _ _ _ _ (raw_in_plane o ent)
  rw [eval_raw,eval_raw] at basis
  have hu : U=0 := by
    by_contra un
    have uq : (U:ℚ)≠0 := by exact_mod_cast un
    apply verschieden
    refine ⟨(rawValue r e:ℚ)/rawValue r f,div_pos ep fp,?_⟩
    intro x y z h plane
    have row := reihe x y z h plane
    field_simp [fp.ne']
    apply mul_left_cancel₀ uq
    linear_combination (rawValue r f:ℚ)*row-eval f x y z h*basis
  subst U
  simp only [Int.cast_zero,zero_mul,zero_add] at basis
  have v0 := (mul_eq_zero.mp basis).resolve_right fp.ne'
  exact ⟨rfl,by exact_mod_cast v0⟩

#print axioms unabhaengig
end ZweiFormen
