import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The three vertices are ordered by their positive values u < v < w.
Each edge is oriented from its smaller to its larger value. Its
normalized tangent scale times its vertex increment equals the same
positive step. The middle population pair has double the normalized
scale in the raw counts, and carries the negative sign in the entropy
tangent equation. The final theorem handles all three edge assignments.
-/

namespace ThermalTriangle

noncomputable def logSecant (u v : ℝ) : ℝ :=
  (Real.log v - Real.log u) / (v - u)

/-- The length-weighted secants add exactly at the intermediate vertex. -/
theorem weighted_identity {u v w : ℝ} (huv : u < v) (hvw : v < w) :
    (w - u) * logSecant u w =
    (v - u) * logSecant u v + (w - v) * logSecant v w := by
  have cancel {x y : ℝ} (hxy : x < y) :
      (y - x) * logSecant x y = Real.log y - Real.log x := by
    unfold logSecant
    rw [mul_comm, div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')]
  rw [cancel (huv.trans hvw), cancel huv, cancel hvw]
  ring

/-- The secant on the full interval lies strictly between the short secants. -/
theorem strictly_ordered {u v w : ℝ} (hu : 0 < u) (huv : u < v) (hvw : v < w) :
    logSecant v w < logSecant u w ∧ logSecant u w < logSecant u v := by
  have hadj : logSecant v w < logSecant u v :=
    strictConcaveOn_log_Ioi.slope_anti_adjacent hu (hu.trans (huv.trans hvw)) huv hvw
  have weight := weighted_identity huv hvw
  have hl := mul_pos (sub_pos.mpr huv) (sub_pos.mpr hadj)
  have hr := mul_pos (sub_pos.mpr hvw) (sub_pos.mpr hadj)
  have positive : 0 < w - u := sub_pos.mpr (huv.trans hvw)
  constructor
  · by_contra! backwards
    nlinarith only [weight, hl, mul_nonneg positive.le (sub_nonneg.mpr backwards)]
  · by_contra! backwards
    nlinarith only [weight, hr, mul_nonneg positive.le (sub_nonneg.mpr backwards)]

/-- Equality of the arithmetic and the length-weighted means forces a midpoint. -/
theorem equal_lengths {u v w : ℝ} (hu : 0 < u) (huv : u < v) (hvw : v < w)
    (havg : 2 * logSecant u w = logSecant u v + logSecant v w) :
    v - u = w - v := by
  have ⟨h₁, h₂⟩ := strictly_ordered hu huv hvw
  have prod_zero : ((v-u) - (w-v)) * (logSecant u v - logSecant v w) = 0 := by
    linear_combination (w-u) * havg - 2 * (weighted_identity huv hvw)
  exact sub_eq_zero.mp ((mul_eq_zero.mp prod_zero).resolve_right
    (sub_ne_zero.mpr (h₁.trans h₂).ne'))

inductive Edge where
  | uv | uw | vw
  deriving DecidableEq

/-- The middle edge enters with coefficient -2, both outer edges with +1. -/
def tangentBalance (middle : Edge) (uv uw vw : ℝ) : Prop :=
  match middle with
  | .uv => 2 * uv = uw + vw
  | .uw => 2 * uw = uv + vw
  | .vw => 2 * vw = uv + uw

private theorem scaled_log_ratio {x y scale t : ℝ}
    (hx : 0 < x) (hxy : x < y) (hstep : scale * (y - x) = t) :
    scale * Real.log (y/x) = t * logSecant x y := by
  rw [Real.log_div (hx.trans hxy).ne' hx.ne', ← hstep, mul_assoc]
  congr 1
  unfold logSecant
  rw [mul_comm, div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')]

/-- From the three actual step equations and the signed logarithmic tangent
identity, the long edge must be the middle pair. Its two doubled endpoints
coincide with the outer raw endpoints at u and w respectively.
Hence a triangle with six pairwise distinct raw counts is impossible. -/
theorem triangle_forces_repeated_counts
    (middle : Edge) {u v w t sUV sUW sVW : ℝ} (hu : 0 < u)
    (huv : u < v) (hvw : v < w) (ht : 0 < t)
    (hUV : sUV * (v-u) = t) (hUW : sUW * (w-u) = t) (hVW : sVW * (w-v) = t)
    (hbalance : tangentBalance middle
      (sUV * Real.log (v/u)) (sUW * Real.log (w/u)) (sVW * Real.log (w/v))) :
    middle = .uw ∧ v-u = w-v ∧ sUV * u = (2*sUW) * u ∧ sVW * w = (2*sUW) * w := by
  rw [scaled_log_ratio hu huv hUV, scaled_log_ratio hu (huv.trans hvw) hUW,
      scaled_log_ratio (hu.trans huv) hvw hVW] at hbalance
  have ⟨h₁, h₂⟩ := strictly_ordered hu huv hvw
  have low : t * logSecant v w < t * logSecant u w := by
    nlinarith only [mul_pos ht (sub_pos.mpr h₁)]
  have high : t * logSecant u w < t * logSecant u v := by
    nlinarith only [mul_pos ht (sub_pos.mpr h₂)]
  cases middle with
  | uv =>
    change 2 * (t * logSecant u v) = t * logSecant u w + t * logSecant v w at hbalance
    linarith only [low, high, hbalance]
  | vw =>
    change 2 * (t * logSecant v w) = t * logSecant u v + t * logSecant u w at hbalance
    linarith only [low, high, hbalance]
  | uw =>
    change 2 * (t * logSecant u w) = t * logSecant u v + t * logSecant v w at hbalance
    have havg : 2 * logSecant u w = logSecant u v + logSecant v w := by
      apply mul_left_cancel₀ ht.ne'
      linear_combination hbalance
    have hmid := equal_lengths hu huv hvw havg
    have hlong : w - u = 2 * (v - u) := by linarith only [hmid]
    have heqUV : sUV = 2*sUW := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr huv.ne')
      rw [hUV, ← hUW, hlong]
      ring
    have heqVW : sVW = 2*sUW := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr hvw.ne')
      rw [hVW, ← hUW, hlong, hmid]
      ring
    exact ⟨rfl, hmid, congrArg (· * u) heqUV, congrArg (· * w) heqVW⟩

/-- Restore the extra factor of two exactly on the middle pair. -/
def rawScale (middle edge : Edge) (s : ℝ) : ℝ :=
  if middle = edge then 2 * s else s

/-- Distinctness on the two incidences at the lowest vertex already excludes
the balanced triangle. Pairwise distinctness of all six counts implies it. -/
theorem no_triangle (middle : Edge) {u v w t sUV sUW sVW : ℝ} (hu : 0 < u)
    (huv : u < v) (hvw : v < w) (ht : 0 < t)
    (hUV : sUV * (v-u) = t) (hUW : sUW * (w-u) = t) (hVW : sVW * (w-v) = t)
    (hbalance : tangentBalance middle
      (sUV * Real.log (v/u)) (sUW * Real.log (w/u)) (sVW * Real.log (w/v)))
    (distinct : rawScale middle .uv sUV * u ≠ rawScale middle .uw sUW * u) :
    False := by
  obtain ⟨rfl, _, heq, _⟩ :=
    triangle_forces_repeated_counts middle hu huv hvw ht hUV hUW hVW hbalance
  exact distinct (by simpa [rawScale] using heq)

#print axioms triangle_forces_repeated_counts
#print axioms no_triangle

end ThermalTriangle
