import Height
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-!
Projection onto prime powers strictly largest at one representative.
There is no restriction on the total prime support.
-/

namespace ThermalPrimeParts

open Finset

/-- Keep the full multiplicity of each prime in the specified set. -/
def part (s : Finset ℕ) (n : ℕ) : ℕ :=
  (n.factorization.filter (fun p => p ∈ s)).prod (· ^ ·)

private theorem filtered_prime (s : Finset ℕ) (n p : ℕ)
    (hp : p ∈ (n.factorization.filter (fun r => r ∈ s)).support) : p.Prime := by
  rw [Finsupp.support_filter, Finset.mem_filter] at hp
  exact Nat.prime_of_mem_primeFactors hp.1

theorem part_ne_zero (s : Finset ℕ) (n : ℕ) : part s n ≠ 0 := by
  apply Finsupp.prod_ne_zero_iff.mpr
  intro p hp
  exact pow_ne_zero _ (filtered_prime s n p hp).ne_zero

theorem valuation_part (s : Finset ℕ) (n p : ℕ) :
    (part s n).factorization p = if p ∈ s then n.factorization p else 0 := by
  unfold part
  rw [Nat.prod_pow_factorization_eq_self (filtered_prime s n), Finsupp.filter_apply]

theorem part_dvd (s : Finset ℕ) (n : ℕ) (hn : n ≠ 0) : part s n ∣ n := by
  apply (Nat.factorization_le_iff_dvd (part_ne_zero s n) hn).mp
  intro p
  rw [valuation_part]
  split <;> omega

/-- A prime must divide its own representative and must beat every other index. -/
def selected {k : ℕ} (n : Fin k → ℕ) (i : Fin k) : Finset ℕ :=
  (n i).primeFactors.filter (fun p => ∀ j, j ≠ i →
    (n j).factorization p < (n i).factorization p)

def remainder {k : ℕ} (n : Fin k → ℕ) (i : Fin k) : Finset ℕ :=
  (n i).primeFactors \ selected n i

theorem split_product {k : ℕ} (n : Fin k → ℕ) (hn : ∀ i, n i ≠ 0) (i : Fin k) :
    part (selected n i) (n i) * part (remainder n i) (n i) = n i := by
  apply Nat.eq_of_factorization_eq (mul_ne_zero (part_ne_zero _ _) (part_ne_zero _ _)) (hn i)
  intro p
  rw [Nat.factorization_mul (part_ne_zero _ _) (part_ne_zero _ _), Finsupp.add_apply,
    valuation_part, valuation_part]
  by_cases own : p ∈ (n i).primeFactors
  · by_cases win : p ∈ selected n i <;> simp [remainder, own, win]
  · have lose : p ∉ selected n i := fun h => own (Finset.mem_filter.mp h).1
    have zero : (n i).factorization p = 0 := Finsupp.notMem_support_iff.mp own
    simp [remainder, own, lose, zero]

theorem other_part_dvd_gcd {k : ℕ} (n : Fin k → ℕ) (hn : ∀ i, n i ≠ 0)
    {i j : Fin k} (different : j ≠ i) :
    part (selected n i) (n j) ∣ (n i).gcd (n j) := by
  apply Nat.dvd_gcd _ (part_dvd _ _ (hn j))
  apply (Nat.factorization_le_iff_dvd (part_ne_zero _ _) (hn i)).mp
  intro p
  rw [valuation_part]
  split
  next win => exact ((Finset.mem_filter.mp win).2 j different).le
  next => exact Nat.zero_le _

theorem remainder_dvd_gcd_product {k : ℕ} (n : Fin k → ℕ)
    (hn : ∀ i, n i ≠ 0) (i : Fin k) :
    part (remainder n i) (n i) ∣ ∏ j ∈ univ.erase i, (n i).gcd (n j) := by
  have positive (j : Fin k) : (n i).gcd (n j) ≠ 0 :=
    (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (hn i))).ne'
  have hprod : (∏ j ∈ univ.erase i, (n i).gcd (n j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => positive j)
  apply (Nat.factorization_le_iff_dvd (part_ne_zero _ _) hprod).mp
  intro p
  rw [valuation_part]
  split
  next hp =>
    obtain ⟨present, lose⟩ := Finset.mem_sdiff.mp hp
    have witness : ∃ j, j ≠ i ∧ (n i).factorization p ≤ (n j).factorization p := by
      by_contra! absent
      exact lose (Finset.mem_filter.mpr ⟨present, absent⟩)
    obtain ⟨j, hji, hle⟩ := witness
    have divides := Finset.dvd_prod_of_mem (fun a => (n i).gcd (n a))
      (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)
    have ineq := (Nat.factorization_le_iff_dvd (positive j) hprod).mpr divides p
    simpa [Nat.factorization_gcd (hn i) (hn j), Finsupp.inf_apply, min_eq_left hle]
      using ineq
  next => exact Nat.zero_le _

/-- Natural-log projection of a positive number onto selected prime powers. -/
noncomputable def projection (s : Finset ℕ) (n : ℕ) : ℝ :=
  Real.log (part s n : ℝ)

theorem part_as_product (s : Finset ℕ) (n : ℕ) :
    part s n = ∏ p ∈ s, p ^ n.factorization p := by
  unfold part Finsupp.prod
  rw [Finsupp.support_filter]
  calc
    _ = ∏ p ∈ n.factorization.support.filter (fun p => p ∈ s),
            p ^ n.factorization p := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [Finsupp.filter_apply_pos _ _ (Finset.mem_filter.mp hp).2]
    _ = ∏ p ∈ s, p ^ n.factorization p := by
      apply Finset.prod_subset (fun p hp => (Finset.mem_filter.mp hp).2)
      intro p hp excluded
      have h0 : p ∉ n.factorization.support :=
        fun hs => excluded (Finset.mem_filter.mpr ⟨hs, hp⟩)
      simp [Finsupp.notMem_support_iff.mp h0]

theorem projection_eq_sum (s : Finset ℕ) (n : ℕ) (primes : ∀ p ∈ s, p.Prime) :
    projection s n = ∑ p ∈ s, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
  unfold projection
  rw [part_as_product, Nat.cast_prod]
  push_cast
  rw [Real.log_prod (fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr (primes p hp).ne_zero))]
  simp only [Real.log_pow]

theorem projection_bounds (s : Finset ℕ) {n C : ℕ} (hn : n ≠ 0) (hC : n ≤ C) :
    0 ≤ projection s n ∧ projection s n ≤ Real.log (C : ℝ) := by
  constructor
  · exact Real.log_natCast_nonneg _
  apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (part_ne_zero s n))
  exact_mod_cast (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (part_dvd s n hn)).trans hC

theorem other_projection_upper {k C : ℕ} (n : Fin k → ℕ) (hn : ∀ i, n i ≠ 0)
    (hg : ∀ i j, j ≠ i → (n i).gcd (n j) ≤ C) {i j : Fin k} (hji : j ≠ i) :
    projection (selected n i) (n j) ≤ Real.log (C : ℝ) := by
  apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (part_ne_zero _ _))
  have hpos := Nat.gcd_pos_of_pos_left (n j) (Nat.pos_of_ne_zero (hn i))
  exact_mod_cast (Nat.le_of_dvd hpos (other_part_dvd_gcd n hn hji)).trans (hg i j hji)

theorem own_projection_lower {k C : ℕ} (n : Fin k → ℕ) (hn : ∀ i, n i ≠ 0)
    (hg : ∀ i j, j ≠ i → (n i).gcd (n j) ≤ C) (i : Fin k) :
    Real.log (n i : ℝ) - ((k-1 : ℕ) : ℝ) * Real.log (C : ℝ) ≤
      projection (selected n i) (n i) := by
  let rest := part (remainder n i) (n i)
  have hpos : 0 < ∏ j ∈ univ.erase i, (n i).gcd (n j) :=
    Finset.prod_pos (fun j _ => Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (hn i)))
  have hbound : rest ≤ C ^ (k - 1) := by
    calc
      rest ≤ ∏ j ∈ univ.erase i, (n i).gcd (n j) :=
        Nat.le_of_dvd hpos (remainder_dvd_gcd_product n hn i)
      _ ≤ ∏ _j ∈ univ.erase i, C := Finset.prod_le_prod' (fun j hj =>
        hg _ _ (Finset.ne_of_mem_erase hj))
      _ = _ := by simp
  have hlog : Real.log (rest : ℝ) ≤ ((k-1 : ℕ) : ℝ) * Real.log (C : ℝ) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (part_ne_zero _ _))
    exact_mod_cast hbound
  have heq : projection (selected n i) (n i) + Real.log (rest : ℝ) = Real.log (n i : ℝ) := by
    unfold projection
    rw [← Real.log_mul (Nat.cast_ne_zero.mpr (part_ne_zero _ _))
      (Nat.cast_ne_zero.mpr (part_ne_zero _ _)), ← Nat.cast_mul]
    exact congrArg (fun z : ℕ => Real.log (z : ℝ)) (split_product n hn i)
  linarith

/-- Contribution of the raw endpoint slopes. A root-child column can
choose equal slopes and loses its entire correction term. -/
noncomputable def slopePenalty (u v : ℕ) : ℝ := if u = v then 0 else 1

theorem slope_error (s : Finset ℕ) {u v C : ℕ} (hu : u ≠ 0) (hv : v ≠ 0)
    (huC : u ≤ C) (hvC : v ≤ C) :
    |projection s u - projection s v| ≤ slopePenalty u v * Real.log (C : ℝ) := by
  by_cases eq : u = v
  · simp [eq, slopePenalty]
  · have hu' := projection_bounds s hu huC
    have hv' := projection_bounds s hv hvC
    rw [slopePenalty, if_neg eq, one_mul]
    exact abs_le.mpr ⟨by linarith [hu'.1, hv'.2], by linarith [hv'.1, hu'.2]⟩

/-- Entry with numerator representative n(j), root representative n(r),
and respective slopes v and u. -/
noncomputable def entry {k : ℕ} (n : Fin k → ℕ) (i j r : Fin k) (u v : ℕ) : ℝ :=
  projection (selected n i) (n j) - projection (selected n i) (n r) +
  (projection (selected n i) u - projection (selected n i) v)

theorem off_diagonal_entry {k C : ℕ} (n : Fin k → ℕ) (hn : ∀ i, n i ≠ 0)
    (hg : ∀ i j, j ≠ i → (n i).gcd (n j) ≤ C) (i j r : Fin k) (hj : j ≠ i) (hr : r ≠ i)
    {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) (huC : u ≤ C) (hvC : v ≤ C) :
    |entry n i j r u v| ≤ (1 + slopePenalty u v) * Real.log (C : ℝ) := by
  let s := selected n i
  have hj0 : 0 ≤ projection s (n j) := Real.log_natCast_nonneg _
  have hr0 : 0 ≤ projection s (n r) := Real.log_natCast_nonneg _
  have hj1 := other_projection_upper n hn hg hj
  have hr1 := other_projection_upper n hn hg hr
  have hd : |projection s (n j) - projection s (n r)| ≤ Real.log (C : ℝ) :=
    abs_le.mpr ⟨by dsimp [s] at *; linarith, by dsimp [s] at *; linarith⟩
  calc
    _ ≤ |projection s (n j) - projection s (n r)| +
            |projection s u - projection s v| := abs_add_le _ _
    _ ≤ _ := by
      rw [add_mul, one_mul]
      exact add_le_add hd (slope_error s hu hv huC hvC)

theorem diagonal_entry {k A C : ℕ} (n : Fin k → ℕ) (hn : ∀ i, n i ≠ 0)
    (hg : ∀ i j, j ≠ i → (n i).gcd (n j) ≤ C) (i r : Fin k) (hr : r ≠ i)
    (hA : A ≠ 0) (hC : C ≠ 0) (large : A < 2 * C * n i)
    {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) (huC : u ≤ C) (hvC : v ≤ C) :
    Real.log (A : ℝ) - Real.log 2 - ((k : ℝ) + 1 + slopePenalty u v) * Real.log (C : ℝ) <
      entry n i i r u v := by
  have hnlog : Real.log (A : ℝ) < Real.log 2 + Real.log (C : ℝ) + Real.log (n i : ℝ) := by
    rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Nat.cast_ne_zero.mpr hC),
      ← Real.log_mul (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hC))
        (Nat.cast_ne_zero.mpr (hn i))]
    apply Real.log_lt_log (by exact_mod_cast Nat.pos_of_ne_zero hA)
    exact_mod_cast large
  have hown := own_projection_lower n hn hg i
  have hr' := other_projection_upper n hn hg hr
  have hs := (abs_le.mp (slope_error (selected n i) hu hv huC hvC)).1
  have hk : 1 ≤ k := by have := i.isLt; omega
  rw [Nat.cast_sub hk, Nat.cast_one] at hown
  unfold entry
  linarith only [hnlog, hown, hr', hs]

/-- A single implication from the representative and slope data to the
integer bound. Child labels are distinct and never equal a root label.
The paper obtains the gcd bound from minors, chooses the roots, and
proves singularity using the edge-valuation columns of the forest. -/
theorem forest_height {e k A C : ℕ} (n : Fin k → ℕ) (hn : ∀ i, n i ≠ 0)
    (hg : ∀ i j, j ≠ i → (n i).gcd (n j) ≤ C)
    (child root : Fin e → Fin k) (injective : Function.Injective child)
    (separate : ∀ i j, root i ≠ child j)
    (u v : Fin e → ℕ) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (huC : ∀ i, u i ≤ C) (hvC : ∀ i, v i ≤ C)
    (hA : A ≠ 0) (hC : C ≠ 0) (large : ∀ i, A < 2 * C * n (child i))
    (marked : Finset (Fin e)) (equalSlope : ∀ i ∈ marked, u i = v i)
    (size : k = e + marked.card)
    (singular : Matrix.det (fun i j => entry n (child i) (child j) (root j) (u j) (v j)) = 0) :
    A ≤ 2 * C ^ (3 * e) := by
  let h := fun i => slopePenalty (u i) (v i)
  let G : Matrix (Fin e) (Fin e) ℝ :=
    fun i j => entry n (child i) (child j) (root j) (u j) (v j)
  have diag (i : Fin e) : Real.log (A : ℝ) - Real.log 2 -
      ((k : ℝ) + 1 + h i) * Real.log (C : ℝ) ≤ |G i i| :=
    (diagonal_entry n hn hg (child i) (root i) (separate i i) hA hC (large i)
      (hu i) (hv i) (huC i) (hvC i)).le.trans (le_abs_self _)
  have off (i j : Fin e) (different : i ≠ j) :
      |G i j| ≤ (1 + h j) * Real.log (C : ℝ) :=
    off_diagonal_entry n hn hg (child i) (child j) (root j)
      (fun eq => different (injective eq).symm) (separate j i)
      (hu j) (hv j) (huC j) (hvC j)
  have hz := ThermalHeight.forest_estimate marked size h
    (fun i hi => by simp [h, slopePenalty, equalSlope i hi])
    (fun i => by simp [h, slopePenalty]; split <;> norm_num)
    G (Real.log (C : ℝ)) (Real.log (A : ℝ) - Real.log 2)
    (Real.log_natCast_nonneg C) diag off singular
  have hpos : 0 < (2 * C ^ (3 * e) : ℕ) := by positivity
  have log_le : Real.log (A : ℝ) ≤ Real.log ((2 * C ^ (3 * e) : ℕ) : ℝ) := by
    push_cast
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ (Nat.cast_ne_zero.mpr hC)), Real.log_pow]
    push_cast
    linarith only [hz]
  exact_mod_cast (Real.log_le_log_iff
    (by exact_mod_cast Nat.pos_of_ne_zero hA) (by exact_mod_cast hpos)).mp log_le

/-- Signed prime valuation of a ratio of two raw positive counts. -/
def ratioVal (top bottom p : ℕ) : ℤ :=
  (top.factorization p : ℤ) - (bottom.factorization p : ℤ)

/-- The actual selected-prime projection of a raw edge-valuation matrix.
Rows have finite prime support, with no bound imposed on the number of
distinct primes occurring among the representatives or raw edge counts. -/
noncomputable def weightedEdges {k e : ℕ} (n : Fin k → ℕ)
    (child : Fin e → Fin k) (lo hi : Fin e → ℕ) : Matrix (Fin e) (Fin e) ℝ :=
  fun i a => ∑ p ∈ selected n (child i), Real.log (p : ℝ) * (ratioVal (hi a) (lo a) p : ℝ)

/-- Path sums of raw edge valuations give the root-relative column,
including the endpoint slope corrections. R contains the signed path
coefficients. The proof works for arbitrary integral coefficients. -/
theorem entries_from_paths {k e : ℕ} (n : Fin k → ℕ)
    (child root : Fin e → Fin k) (u v lo hi : Fin e → ℕ)
    (R : Matrix (Fin e) (Fin e) ℤ)
    (pathExponents : ∀ j p, ratioVal (n (child j)) (n (root j)) p + ratioVal (u j) (v j) p =
        ∑ a, ratioVal (hi a) (lo a) p * R a j) :
    (fun i j => entry n (child i) (child j) (root j) (u j) (v j)) =
      weightedEdges n child lo hi * (R.map (Int.cast : ℤ → ℝ)) := by
  ext i j
  let S := selected n (child i)
  have primes : ∀ p ∈ S, Nat.Prime p := fun _ hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have cast_path (p : ℕ) : (((n (child j)).factorization p : ℝ) -
      ((n (root j)).factorization p : ℝ) + ((u j).factorization p : ℝ)
      - ((v j).factorization p : ℝ)) =
      ∑ a, (ratioVal (hi a) (lo a) p : ℝ) * (R a j : ℝ) := by
    have rawCast : ((ratioVal (n (child j)) (n (root j)) p : ℝ) +
        (ratioVal (u j) (v j) p : ℝ)) =
        ∑ a, (ratioVal (hi a) (lo a) p : ℝ) * (R a j : ℝ) := by
      exact_mod_cast pathExponents j p
    simp only [ratioVal, Int.cast_sub, Int.cast_natCast] at rawCast ⊢
    linarith only [rawCast]
  change projection S (n (child j)) - projection S (n (root j)) +
      (projection S (u j) - projection S (v j)) =
      ∑ a, (∑ p ∈ S, Real.log (p : ℝ) * (ratioVal (hi a) (lo a) p : ℝ)) * (R a j : ℝ)
  simp only [projection_eq_sum S _ primes, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  calc
    _ = ∑ p ∈ S, Real.log (p : ℝ) * ((((n (child j)).factorization p : ℝ) -
          ((n (root j)).factorization p : ℝ)) + ((u j).factorization p : ℝ)
           - ((v j).factorization p : ℝ)) := by
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ = ∑ p ∈ S, Real.log (p : ℝ) * (∑ a, (ratioVal (hi a) (lo a) p : ℝ) * (R a j : ℝ)) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [cast_path p]
    _ = _ := by simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm

/-- A nonzero integer tangent in the kernel of every raw prime row
remains in the kernel after the finite weighted row projections. -/
theorem weighted_edges_singular {k e : ℕ} (n : Fin k → ℕ) (child : Fin e → Fin k)
    (lo hi : Fin e → ℕ) (t : Fin e → ℤ) (nonzero : t ≠ 0)
    (tangent : ∀ p, ∑ a, ratioVal (hi a) (lo a) p * t a = 0) :
    (weightedEdges n child lo hi).det = 0 := by
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨fun a => (t a : ℝ), ?_, ?_⟩
  · intro no
    apply nonzero
    ext a
    have van : (t a : ℝ) = 0 := congrFun no a
    exact_mod_cast van
  · ext i
    let S := selected n (child i)
    change (∑ a, (∑ p ∈ S, Real.log (p : ℝ) *
      (ratioVal (hi a) (lo a) p : ℝ)) * (t a : ℝ)) = 0
    have cast_tangent (p : ℕ) : ∑ a, (ratioVal (hi a) (lo a) p : ℝ) * (t a : ℝ) = 0 := by
      exact_mod_cast tangent p
    calc
      _ = ∑ p ∈ S, Real.log (p : ℝ) *
            (∑ a, (ratioVal (hi a) (lo a) p : ℝ) * (t a : ℝ)) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      _ = 0 := by simp [cast_tangent]

/-- The entire forest height implication with entrywise path data and raw
integer tangent supplied. Singularities and ranks of projected matrices
are all proved internally. -/
theorem forest_height_from_paths {e k A C : ℕ} (n : Fin k → ℕ) (hn : ∀ i, n i ≠ 0)
    (hg : ∀ i j, j ≠ i → (n i).gcd (n j) ≤ C)
    (child root : Fin e → Fin k) (injective : Function.Injective child)
    (separate : ∀ i j, root i ≠ child j)
    (u v : Fin e → ℕ) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (huC : ∀ i, u i ≤ C) (hvC : ∀ i, v i ≤ C)
    (hA : A ≠ 0) (hC : C ≠ 0) (large : ∀ i, A < 2 * C * n (child i))
    (marked : Finset (Fin e)) (equalSlope : ∀ i ∈ marked, u i = v i)
    (size : k = e + marked.card)
    (lo hi : Fin e → ℕ) (R : Matrix (Fin e) (Fin e) ℤ) (t : Fin e → ℤ)
    (nonzero : t ≠ 0)
    (tangent : ∀ p, ∑ a, ratioVal (hi a) (lo a) p * t a = 0)
    (pathExponents : ∀ j p, ratioVal (n (child j)) (n (root j)) p + ratioVal (u j) (v j) p =
        ∑ a, ratioVal (hi a) (lo a) p * R a j) :
    A ≤ 2 * C ^ (3 * e) := by
  apply forest_height n hn hg child root injective separate u v hu hv huC hvC hA hC
    large marked equalSlope size
  rw [entries_from_paths n child root u v lo hi R pathExponents, Matrix.det_mul,
    weighted_edges_singular n child lo hi t nonzero tangent, zero_mul]

end ThermalPrimeParts

#print axioms ThermalPrimeParts.other_part_dvd_gcd
#print axioms ThermalPrimeParts.remainder_dvd_gcd_product
#print axioms ThermalPrimeParts.projection_eq_sum
#print axioms ThermalPrimeParts.off_diagonal_entry
#print axioms ThermalPrimeParts.diagonal_entry

#print axioms ThermalPrimeParts.forest_height

#print axioms ThermalPrimeParts.forest_height_from_paths
