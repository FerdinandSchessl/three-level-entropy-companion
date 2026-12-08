import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
Complementary minors of a four-by-six system of integer equations.
The variables are indexed by four retained columns and two distinguished
columns. The order chooses the signs of the three determinants. Column
selection and determinantal rank conditions are explicit. The integer
four-column minor estimate and a bounded tangent vector are proved below.
-/

namespace ThermalKernelMinors

open Matrix
open scoped Matrix

abbrev Pivot := Fin 4
abbrev Column := Sum Pivot Bool

def counts (x : Pivot → ℤ) (a b : ℤ) : Column → ℤ
  | .inl j => x j
  | .inr false => a
  | .inr true => b

def columns (M : Matrix Pivot Pivot ℤ) (u v : Pivot → ℤ) : Matrix Pivot Column ℤ :=
  fun i => counts (M i) (u i) (v i)

/-- The four original row equations, with any chosen two variables placed last. -/
theorem split_equations (M : Matrix Pivot Pivot ℤ) (u v x : Pivot → ℤ) (a b : ℤ)
    (rows : (columns M u v) *ᵥ counts x a b = 0) :
    M *ᵥ x + a • u + b • v = 0 := by
  funext i
  have h := congrFun rows i
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_bool,
    columns, counts, Pi.zero_apply] at h
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  change (∑ j, M i j * x j) + a * u i + b * v i = 0
  linarith only [h]

/-- The two replacement determinants are the signed complementary minors
omitting one distinguished column and the pivot column j. This also holds
when the retained matrix is singular. -/
theorem complementary_minor_identity
    (M : Matrix Pivot Pivot ℤ) (u v x : Pivot → ℤ) (a b : ℤ)
    (rows : (columns M u v) *ᵥ counts x a b = 0) (j : Pivot) :
    M.det * x j + a * (M.updateCol j u).det + b * (M.updateCol j v).det = 0 := by
  have h := congrArg M.cramer (split_equations M u v x a b rows)
  have hx : M.cramer (M *ᵥ x) = M.det • x := by
    rw [M.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [map_add, map_add, map_smul, map_smul, map_zero, hx] at h
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, M.cramer_apply]
    using congrFun h j

/-- A primitive six-coordinate gcd makes the pair gcd divide the actual
four-column determinant. The gcd is taken over all six coordinates in ℤ. -/
theorem pair_gcd_dvd_minor
    (M : Matrix Pivot Pivot ℤ) (u v x : Pivot → ℤ) (a b : ℤ)
    (rows : (columns M u v) *ᵥ counts x a b = 0)
    (primitive : Finset.univ.gcd (counts x a b) = 1) :
    (Int.gcd a b : ℤ) ∣ M.det := by
  let g : ℤ := Int.gcd a b
  have ha : g ∣ a := Int.gcd_dvd_left a b
  have hb : g ∣ b := Int.gcd_dvd_right a b
  have hall : ∀ j : Column, g ∣ M.det * counts x a b j := by
    intro j
    cases j with
    | inl i =>
        have h := complementary_minor_identity M u v x a b rows i
        change g ∣ M.det * x i
        have heq : M.det * x i = -(a * (M.updateCol i u).det + b * (M.updateCol i v).det) := by
          linarith only [h]
        rw [heq, dvd_neg]
        exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)
    | inr k =>
        cases k
        · exact dvd_mul_of_dvd_right ha _
        · exact dvd_mul_of_dvd_right hb _
  have hd : g ∣ Finset.univ.gcd (fun i => M.det * counts x a b i) :=
    Finset.dvd_gcd (fun i _ => hall i)
  rw [Finset.gcd_mul_left, primitive, mul_one] at hd
  exact hd.trans (normalize_associated M.det).dvd

/-- The gcd formulation of primitivity follows from an explicit Bézout
certificate for the six counts. -/
theorem primitive_of_bezout (x : Pivot → ℤ) (a b : ℤ) (coeff : Column → ℤ)
    (certificate : (∑ j, coeff j * counts x a b j) = 1) :
    Finset.univ.gcd (counts x a b) = 1 := by
  have hd : Finset.univ.gcd (counts x a b) ∣ (1:ℤ) := by
    rw [← certificate]
    apply Finset.dvd_sum
    intro i hi
    exact dvd_mul_of_dvd_right (Finset.gcd_dvd hi) _
  simpa only [Finset.normalize_gcd] using normalize_eq_one.mpr (isUnit_of_dvd_one hd)

/-- With the integral minor and its absolute size available, the
distinct-class estimate follows for the actual pair gcd. -/
theorem pair_gcd_bound
    (M : Matrix Pivot Pivot ℤ) (u v x : Pivot → ℤ) (a b : ℤ)
    (rows : (columns M u v) *ᵥ counts x a b = 0)
    (primitive : Finset.univ.gcd (counts x a b) = 1)
    (nonsingular : M.det ≠ 0) (C : ℕ) (bound : M.det.natAbs ≤ C) :
    Int.gcd a b ≤ C := by
  have h := Int.natAbs_dvd_natAbs.mpr (pair_gcd_dvd_minor M u v x a b rows primitive)
  have hd : Int.gcd a b ∣ M.det.natAbs := by simpa only [Int.natAbs_natCast] using h
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr nonsingular) hd).trans bound

/-- Cramer's relation also bounds each retained coordinate using the two
selected ones, with no division in the coefficient ring. -/
theorem coordinate_bound
    (M : Matrix Pivot Pivot ℤ) (u v x : Pivot → ℤ) (a b : ℤ)
    (rows : (columns M u v) *ᵥ counts x a b = 0) (j : Pivot)
    (nonsingular : M.det ≠ 0) (C : ℤ)
    (hu : |(M.updateCol j u).det| ≤ C) (hv : |(M.updateCol j v).det| ≤ C) :
    |x j| ≤ C*(|a| + |b|) := by
  have h := complementary_minor_identity M u v x a b rows j
  have heq : M.det * x j = -(a*(M.updateCol j u).det + b*(M.updateCol j v).det) := by
    linarith only [h]
  have hdet : 1 ≤ |M.det| := by have := abs_pos.mpr nonsingular; omega
  calc
    |x j| ≤ |M.det| * |x j| := by
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right hdet (abs_nonneg (x j)))
    _ = |a*(M.updateCol j u).det + b*(M.updateCol j v).det| := by
      rw [← abs_mul, heq, abs_neg]
    _ ≤ |a*(M.updateCol j u).det| + |b*(M.updateCol j v).det| := abs_add_le _ _
    _ ≤ C*(|a| + |b|) := by
      rw [abs_mul, abs_mul]
      nlinarith only [mul_le_mul_of_nonneg_left hu (abs_nonneg a),
        mul_le_mul_of_nonneg_left hv (abs_nonneg b)]

/-- Translate a primitive common-step quadruple into integer coefficients
multiplying a, b, c and A. The coefficients on v and w can be zero. -/
theorem primitive_step_bezout (a b c A t : ℤ) (step : A=a+t)
    (primitive : Int.gcd (Int.gcd a b : ℤ) (Int.gcd c t : ℤ) = 1) :
    ∃ α β γ δ : ℤ, α*a+β*b+γ*c+δ*A=1 := by
  let g : ℤ := Int.gcd a b
  let h : ℤ := Int.gcd c t
  obtain ⟨u,v,huv⟩ : ∃ u v : ℤ, g = a*u+b*v :=
    ⟨Int.gcdA a b, Int.gcdB a b, Int.gcd_eq_gcd_ab a b⟩
  obtain ⟨r,s,hrs⟩ : ∃ r s : ℤ, h = c*r+t*s :=
    ⟨Int.gcdA c t, Int.gcdB c t, Int.gcd_eq_gcd_ab c t⟩
  obtain ⟨y,z,hyz⟩ : ∃ y z : ℤ, (1:ℤ) = g*y+h*z := by
    refine ⟨Int.gcdA g h, Int.gcdB g h, ?_⟩
    have pp : Int.gcd g h = 1 := primitive
    simpa only [pp, Int.cast_ofNat_Int, Nat.cast_one] using Int.gcd_eq_gcd_ab g h
  refine ⟨u*y-s*z,v*y,r*z,s*z,?_⟩
  rw [step, huv, hrs] at *
  linear_combination -hyz

/-- In the original order the primitive common step implies exactly the
six-coordinate gcd used in the minor divisibility lemma. -/
theorem primitive_raw_of_step (a b c A v w t : ℤ) (step : A=a+t)
    (primitive : Int.gcd (Int.gcd a b : ℤ) (Int.gcd c t : ℤ) = 1) :
    Finset.univ.gcd (counts ![a,b,c,A] v w) = 1 := by
  obtain ⟨α, β, γ, δ, cert⟩ := primitive_step_bezout a b c A t step primitive
  apply primitive_of_bezout _ _ _ (counts ![α,β,γ,δ] 0 0)
  simpa [counts, Fintype.sum_sum_type, Fin.sum_univ_four, Fintype.sum_bool,
    add_assoc] using cert

/-- Unit-spaced energy and mass fix the displacement in the integer contrast. -/
theorem common_step (a b c A v w : ℤ)
    (mass : a+b+c=A+v+w) (energy : b+2*c=v+2*w) :
    A=a+(A-a) ∧ v=b-2*(A-a) ∧ w=c+(A-a) := by omega

private theorem weighted_valuation {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (p : ℕ) :
    (a^a*b^b*c^c).factorization p =
    a*a.factorization p+b*b.factorization p+c*c.factorization p := by
  simp [Nat.factorization_mul (mul_ne_zero (pow_ne_zero a ha) (pow_ne_zero b hb))
    (pow_ne_zero c hc), Nat.factorization_mul (pow_ne_zero a ha) (pow_ne_zero b hb),
    Nat.factorization_pow]

private theorem weighted_step (a b c A v w t ua ub uc uA uv uw : ℤ)
    (hA : A=a+t) (hv : v=b-2*t) (hw : w=c+t)
    (balance : a*ua+b*ub+c*uc=A*uA+v*uv+w*uw) :
    a*(uA-ua)+b*(uv-ub)+c*(uw-uc)+t*(uA+uw-2*uv)=0 := by
  rw [hA, hv, hw] at balance
  linear_combination -balance

/-- One row of the arithmetic valuation matrix, for every prime index p,
derived from the original count products, mass and energy over the naturals. -/
theorem count_product_forces_row {a b c A v w : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hA : A ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (mass : a+b+c=A+v+w) (energy : b+2*c=v+2*w)
    (products : a^a*b^b*c^c=A^A*v^v*w^w) (p : ℕ) :
    let val := fun n : ℕ => (n.factorization p : ℤ)
    (a:ℤ)*(val A-val a)+(b:ℤ)*(val v-val b)+(c:ℤ)*(val w-val c)+
      ((A:ℤ)-(a:ℤ))*(val A+val w-2*val v)=0 := by
  dsimp only
  have h := congrArg (fun n : ℕ => n.factorization p) products
  change (a^a*b^b*c^c).factorization p = (A^A*v^v*w^w).factorization p at h
  rw [weighted_valuation ha hb hc, weighted_valuation hA hv hw] at h
  obtain ⟨h1, h2, h3⟩ := common_step (a:ℤ) b c A v w
    (by exact_mod_cast mass) (by exact_mod_cast energy)
  apply weighted_step (a:ℤ) b c A v w ((A:ℤ)-(a:ℤ)) _ _ _ _ _ _ h1 h2 h3
  exact_mod_cast h

/-- The unsigned retained minor, with constant, energy and two valuation rows. -/
def block (e p q : Pivot → ℤ) : Matrix Pivot Pivot ℤ := ![fun _ => 1,e,p,q]

def diff (x : Pivot → ℤ) (i : Fin 3) : ℤ := x i.succ - x 0

def determinant3 (x y z : Fin 3 → ℤ) :=
  x 0*(y 1*z 2-y 2*z 1)-x 1*(y 0*z 2-y 2*z 0)+x 2*(y 0*z 1-y 1*z 0)

/-- Determinant after subtraction of the first column from the last three. -/
theorem det_block (e p q : Pivot → ℤ) :
    (block e p q).det = determinant3 (diff e) (diff p) (diff q) := by
  simp [Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_four, Matrix.det_fin_three,
    block, determinant3, diff, Fin.succAbove, Matrix.submatrix]
  ring

def bit (b : Bool) : ℤ := if b then 1 else 0

-- Direct evaluation of the 4,096 binary cases in the Lean kernel.
set_option maxHeartbeats 4000000 in
private theorem binary_table : ∀ a b c d e f g h i j k l : Bool,
    |determinant3 (diff ![bit a,bit b,bit c,bit d])
      (diff ![bit e,bit f,bit g,bit h]) (diff ![bit i,bit j,bit k,bit l])| ≤ 2 := by
  decide +kernel

private def volume (e p q : Pivot → ℤ) :=
  determinant3 (diff e) (diff p) (diff q)

private theorem binary_volume (e p q : Pivot → Bool) :
    |volume (fun j => bit (e j)) (fun j => bit (p j)) (fun j => bit (q j))| ≤ 2 := by
  have eta (b : Pivot → Bool) : (fun j => bit (b j)) = ![bit (b 0),bit (b 1),bit (b 2),bit (b 3)] := by
    funext j
    fin_cases j <;> rfl
  rw [eta e, eta p, eta q]
  exact binary_table _ _ _ _ _ _ _ _ _ _ _ _

/-- Any bounded nonnegative integer row is a sum of N binary threshold
rows. Applying this to an additive functional controls its value by the
largest absolute value on a binary row, times N. -/
private theorem row_bound (F : (Pivot → ℤ) → ℤ)
    (add : ∀ x y, F (x+y) = F x + F y) (N : ℕ) (x : Pivot → ℕ)
    (hx : ∀ i, x i ≤ N) (C : ℤ)
    (bits : ∀ b : Pivot → Bool, |F (fun i => bit (b i))| ≤ C) :
    |F (fun i => (x i:ℤ))| ≤ (N:ℤ)*C := by
  induction N generalizing x with
  | zero =>
      have hz : (fun i => (x i:ℤ)) = 0 := by
        funext i
        simp [Nat.eq_zero_of_le_zero (hx i)]
      have hF := add 0 0
      simp only [zero_add] at hF
      have : F 0 = 0 := by omega
      simp [hz, this]
  | succ N ih =>
      let b (i : Pivot) := decide (0 < x i)
      let y (i : Pivot) := x i - 1
      have heq : (fun i => (x i:ℤ)) =
          (fun i => (y i:ℤ)) + (fun i => bit (b i)) := by
        funext i
        by_cases h : 0 < x i
        · simp [y, bit, b, h]
        · have hz : x i = 0 := by omega
          simp [y, bit, b, hz]
      have hy := ih y (fun i => by dsimp [y]; have := hx i; omega)
      rw [heq, add]
      calc
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := add_le_add hy (bits b)
        _ = ((N+1:ℕ):ℤ) * C := by push_cast; ring

/-- A raw four-column minor has rows 1, E, P, Q with integer
coordinates. Its bound is sharp for this box. -/
theorem raw_minor_bound (e p q : Pivot → ℕ) (B : ℕ)
    (he : ∀ j, e j ≤ 2) (hp : ∀ j, p j ≤ B) (hq : ∀ j, q j ≤ B) :
    |(block (fun j => (e j:ℤ)) (fun j => (p j:ℤ)) (fun j => (q j:ℤ))).det| ≤ 4*(B:ℤ)^2 := by
  rw [det_block]
  change |volume _ _ _| ≤ _
  calc
    _ ≤ (2:ℤ) * ((B:ℤ)*((B:ℤ)*2)) := by
      refine row_bound (fun r => volume r (fun j => (p j:ℤ)) (fun j => (q j:ℤ)))
        ?_ 2 e he _ (fun eb => ?_)
      · intro x y
        simp [volume, determinant3, diff]
        ring
      · refine row_bound (fun r => volume (fun j => bit (eb j)) r (fun j => (q j:ℤ)))
          ?_ B p hp _ (fun pb => ?_)
        · intro x y
          simp [volume, determinant3, diff]
          ring
        · refine row_bound (fun r => volume (fun j => bit (eb j)) (fun j => bit (pb j)) r)
            ?_ B q hq 2 (binary_volume eb pb)
          intro x y
          simp [volume, determinant3, diff]
          ring
    _ = 4*(B:ℤ)^2 := by ring

theorem raw_minor_sharp (B : ℤ) :
    |(block ![0,0,2,2] ![0,B,0,B] ![0,B,B,0]).det| = 4*B^2 := by
  rw [det_block]
  simp [determinant3, diff]
  ring_nf
  rw [abs_of_nonneg (by positivity)]

/-- Right multiplication assigns a separate common sign to each column. -/
def signedRaw (e p q : Pivot → ℕ) (sign : Pivot → ℤ) : Matrix Pivot Pivot ℤ :=
  block (fun j => (e j:ℤ)) (fun j => (p j:ℤ)) (fun j => (q j:ℤ)) * Matrix.diagonal sign

theorem signed_raw_minor_bound (e p q : Pivot → ℕ) (sign : Pivot → ℤ) (B : ℕ)
    (he : ∀ j, e j ≤ 2) (hp : ∀ j, p j ≤ B) (hq : ∀ j, q j ≤ B)
    (hs : ∀ j, |sign j| = 1) :
    |(signedRaw e p q sign).det| ≤ 4*(B:ℤ)^2 := by
  simpa [signedRaw, Matrix.det_mul, Matrix.det_diagonal, abs_mul, Finset.abs_prod, hs]
    using raw_minor_bound e p q B he hp hq

theorem gcd_bound_for_signed_raw (e p q : Pivot → ℕ) (sign : Pivot → ℤ) (B : ℕ)
    (he : ∀ j, e j ≤ 2) (hp : ∀ j, p j ≤ B) (hq : ∀ j, q j ≤ B)
    (hs : ∀ j, |sign j| = 1) (u v x : Pivot → ℤ) (a b : ℤ)
    (rows : (columns (signedRaw e p q sign) u v) *ᵥ counts x a b = 0)
    (primitive : Finset.univ.gcd (counts x a b) = 1)
    (nonsingular : (signedRaw e p q sign).det ≠ 0) :
    Int.gcd a b ≤ 4*B^2 := by
  apply pair_gcd_bound (signedRaw e p q sign) u v x a b rows primitive nonsingular
  have h := signed_raw_minor_bound e p q sign B he hp hq hs
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h


/-- Signed two-column minors of two edge-valuation rows. -/
def slopeNormal (r s : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![r 1*s 2-r 2*s 1, r 2*s 0-r 0*s 2, r 0*s 1-r 1*s 0]

theorem slope_kernel (r s : Fin 3 → ℤ) :
    dotProduct r (slopeNormal r s) = 0 ∧ dotProduct s (slopeNormal r s) = 0 := by
  constructor <;> simp [dotProduct, slopeNormal, Fin.sum_univ_three] <;> ring

theorem slope_ne_zero {r s : Fin 3 → ℤ}
    (independent_minor : ∃ i j, r i*s j ≠ r j*s i) :
    slopeNormal r s ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [slopeNormal] at h0 h1 h2
  obtain ⟨i,j,hn⟩ := independent_minor
  fin_cases i <;> fin_cases j <;> apply hn <;>
    first | rfl | exact sub_eq_zero.mp h0 | exact (sub_eq_zero.mp h0).symm
          | exact sub_eq_zero.mp h1 | exact (sub_eq_zero.mp h1).symm
          | exact sub_eq_zero.mp h2 | exact (sub_eq_zero.mp h2).symm

theorem slope_bound (r s : Fin 3 → ℤ) (B : ℤ)
    (hr : ∀ i, |r i| ≤ B) (hs : ∀ i, |s i| ≤ B) :
    ∀ i, |slopeNormal r s i| ≤ 2*B^2 := by
  have hb : 0 ≤ B := le_trans (abs_nonneg _) (hr 0)
  have bound (i j : Fin 3) : |r i*s j| ≤ B^2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul (hr i) (hs j) (abs_nonneg _) hb
  have minor (i j : Fin 3) : |r i*s j - r j*s i| ≤ 2*B^2 := by
    calc
      _ ≤ |r i*s j| + |r j*s i| := abs_sub _ _
      _ ≤ B^2+B^2 := add_le_add (bound i j) (bound j i)
      _ = _ := by ring
  intro i
  fin_cases i
  · exact minor 1 2
  · exact minor 2 0
  · exact minor 0 1

/-- Determinantal rank conditions on actual rows imply a bounded
nonzero integral kernel vector for the entire three-column system. -/
theorem bounded_tangent {ι : Type*} (rows : ι → Fin 3 → ℤ) (i j : ι) (B : ℤ)
    (independent_minor : ∃ k l, rows i k*rows j l ≠ rows i l*rows j k)
    (vanishing : ∀ k, determinant3 (rows k) (rows i) (rows j) = 0)
    (hi : ∀ k, |rows i k| ≤ B) (hj : ∀ k, |rows j k| ≤ B) :
    ∃ x : Fin 3 → ℤ, x ≠ 0 ∧ (∀ k, dotProduct (rows k) x = 0) ∧
      ∀ k, |x k| ≤ 2*B^2 := by
  refine ⟨slopeNormal (rows i) (rows j), slope_ne_zero independent_minor, ?_,
    slope_bound (rows i) (rows j) B hi hj⟩
  intro k
  have h := vanishing k
  simp [dotProduct, Fin.sum_univ_three, slopeNormal]
  unfold determinant3 at h
  linear_combination h


end ThermalKernelMinors

#print axioms ThermalKernelMinors.complementary_minor_identity
#print axioms ThermalKernelMinors.pair_gcd_dvd_minor
#print axioms ThermalKernelMinors.count_product_forces_row

#print axioms ThermalKernelMinors.pair_gcd_bound
#print axioms ThermalKernelMinors.coordinate_bound
#print axioms ThermalKernelMinors.primitive_step_bezout

#print axioms ThermalKernelMinors.primitive_of_bezout
#print axioms ThermalKernelMinors.common_step

#print axioms ThermalKernelMinors.primitive_raw_of_step

#print axioms ThermalKernelMinors.raw_minor_bound
#print axioms ThermalKernelMinors.raw_minor_sharp
#print axioms ThermalKernelMinors.gcd_bound_for_signed_raw
#print axioms ThermalKernelMinors.bounded_tangent
