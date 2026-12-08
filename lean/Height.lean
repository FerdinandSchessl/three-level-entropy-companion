import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Supplementary lemmas for the projective height argument. The valuation
matrix and the distinct-class gcd bounds are hypotheses established in
the paper. This file verifies the row-error implication and the final
integer cutoff in the Lean kernel.
-/

namespace ThermalHeight

/-- Beyond 149, one doubling dominates the next step of the
degree-eighteen polynomial on the right of the height estimate. -/
theorem polynomial_step (b : ℕ) (hb : 149 ≤ b) :
    2 * (4 * (b+1)^2)^9 ≤ 2 * (2 * (4 * b^2)^9) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hb
  ring_nf
  omega

theorem exponential_exceeds (b : ℕ) (hb : 149 ≤ b) :
    2 * (4 * b^2)^9 < 2^b := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    calc
      2 * (4 * (b+1)^2)^9 ≤ 2 * (2 * (4 * b^2)^9) := polynomial_step b hb
      _ < 2 * 2^b := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2^(b+1) := by rw [pow_succ, Nat.mul_comm]

/-- Conditional on the proved polynomial height estimate, both advertised
numeric cutoffs follow. Only the lower logarithmic inequality is needed. -/
theorem bound (A B : ℕ) (low : 2^B ≤ A) (high : A ≤ 2 * (4 * B^2)^9) :
    B ≤ 148 ∧ A < 10^48 := by
  have hb : B ≤ 148 := by
    by_contra! hn
    have bad := exponential_exceeds B (by omega)
    omega
  refine ⟨hb, ?_⟩
  calc
    A ≤ 2 * (4 * B^2)^9 := high
    _ ≤ 2 * (4 * 148^2)^9 := by gcongr
    _ < 10^48 := by decide

/-- The analytic step for any number of nonroot vertices. Here z is
log A minus log 2, L is log C, and h records the slope error assigned to
each nonroot column. Singularity is impossible above the stated threshold. -/
theorem projected_matrix_nonsingular {e : ℕ} (G : Matrix (Fin e) (Fin e) ℝ)
    (h : Fin e → ℝ) (k L z : ℝ)
    (diag : ∀ i, z - (k + 1 + h i) * L ≤ |G i i|)
    (off : ∀ i j, i ≠ j → |G i j| ≤ (1 + h j) * L)
    (large : (k + (e : ℝ) + ∑ j, h j) * L < z) : G.det ≠ 0 := by
  apply det_ne_zero_of_sum_row_lt_diag
  intro i
  simp only [Real.norm_eq_abs]
  calc
    ∑ j ∈ Finset.univ.erase i, |G i j| ≤
        ∑ j ∈ Finset.univ.erase i, (1 + h j) * L := by
          apply Finset.sum_le_sum
          intro j hj
          exact off i j (Finset.ne_of_mem_erase hj).symm
    _ = ((e : ℝ) + (∑ j, h j) - (1 + h i)) * L := by
          rw [← Finset.sum_mul, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
          simp [Finset.sum_add_distrib]
    _ < z - (k + 1 + h i) * L := by linarith only [large]
    _ ≤ |G i i| := diag i

/-- In each rooted nonloop tree one child can reuse the slope of its
parent. The marked set contains these distinct nonroots, one per
component. The identity k = e + number of components then pays for all
column errors in at most 3e log C. The graph construction is in the paper. -/
theorem forest_estimate {e k : ℕ} (marked : Finset (Fin e))
    (hk : k = e + marked.card) (h : Fin e → ℝ)
    (hm : ∀ j ∈ marked, h j = 0) (hu : ∀ j, h j ≤ 1)
    (G : Matrix (Fin e) (Fin e) ℝ) (L z : ℝ) (hL : 0 ≤ L)
    (diag : ∀ i, z - ((k : ℝ) + 1 + h i) * L ≤ |G i i|)
    (off : ∀ i j, i ≠ j → |G i j| ≤ (1 + h j) * L)
    (singular : G.det = 0) : z ≤ 3 * (e : ℝ) * L := by
  have hzero : ∑ j ∈ marked, h j = 0 := Finset.sum_eq_zero hm
  have hrest : ∑ j ∈ markedᶜ, h j ≤ (markedᶜ.card : ℝ) := by
    calc
      _ ≤ ∑ _j ∈ markedᶜ, (1 : ℝ) := Finset.sum_le_sum (fun j _ => hu j)
      _ = _ := by simp
  have hsum := Finset.sum_add_sum_compl marked h
  have hcardN : marked.card + markedᶜ.card = e := by
    simp
  have hcard : (marked.card : ℝ) + (markedᶜ.card : ℝ) = (e : ℝ) := by
    exact_mod_cast hcardN
  have hk' : (k : ℝ) = (e : ℝ) + (marked.card : ℝ) := by exact_mod_cast hk
  have hexp : (k : ℝ) + (e : ℝ) + (∑ j, h j) ≤ 3 * (e : ℝ) := by
    linarith only [hzero, hrest, hsum, hcard, hk']
  by_contra! large
  exact projected_matrix_nonsingular G h k L z diag off
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hexp hL) large) singular

end ThermalHeight

#print axioms ThermalHeight.bound
#print axioms ThermalHeight.projected_matrix_nonsingular

#print axioms ThermalHeight.forest_estimate
