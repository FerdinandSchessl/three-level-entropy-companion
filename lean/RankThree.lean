import KernelMinors
import Mathlib.Data.Nat.Log

/-!
The five-column cofactor omitting the largest raw count has fixed energy
row (0,1,2,1,2). All other entries after its first row of ones are integer
valuations. The three valuation bounds may differ.
-/

namespace ThermalRankThree

open Matrix
open scoped Matrix

abbrev Row := Fin 5 → ℤ

def cofactor (p q r : Row) : Matrix (Fin 5) (Fin 5) ℤ :=
  ![fun _ => 1, ![0,1,2,1,2], p,q,r]

def project (x : Row) : Fin 3 → ℤ :=
  ![x 2-2*x 1+x 0, x 3-x 1, x 4-2*x 1+x 0]

def volume (p q r : Row) : ℤ :=
  ThermalKernelMinors.determinant3 (project p) (project q) (project r)

private theorem sum_five (x : Fin 5 → ℤ) : (∑ i, x i) = x 0+x 1+x 2+x 3+x 4 := by
  rw [Fin.sum_univ_succ]
  simp [Fin.sum_univ_four]
  ring

set_option maxHeartbeats 3000000 in
theorem cofactor_reduction (p q r : Row) : (cofactor p q r).det = volume p q r := by
  simp [Matrix.det_succ_row_zero (n := 4), Matrix.det_succ_row_zero (n := 3),
    sum_five, Fin.sum_univ_four, Matrix.det_fin_three, cofactor, volume, project,
    ThermalKernelMinors.determinant3, Fin.succAbove, Matrix.submatrix]
  ring

def bit := ThermalKernelMinors.bit

-- Each Boolean quantifier is checked in the kernel, with both endpoints included.
set_option maxHeartbeats 40000000 in
private theorem binary_table : ∀ a b c d e f g h i j k l m n o : Bool,
    |volume ![bit a,bit b,bit c,bit d,bit e] ![bit f,bit g,bit h,bit i,bit j]
      ![bit k,bit l,bit m,bit n,bit o]| ≤ 4 := by decide +kernel

theorem cube_upper (x y z : Fin 5 → Bool) :
    |volume (fun i => bit (x i)) (fun i => bit (y i)) (fun i => bit (z i))| ≤ 4 := by
  have eta (s : Fin 5 → Bool) : (fun i => bit (s i)) =
      ![bit (s 0),bit (s 1),bit (s 2),bit (s 3),bit (s 4)] := by
    funext i
    fin_cases i <;> rfl
  rw [eta x,eta y,eta z]
  exact binary_table _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem cube_attains_four : volume ![0,0,0,1,1] ![0,0,1,1,0] ![0,1,0,1,0] = 4 := by
  decide +kernel

/-- Split each nonnegative integer row into its binary horizontal slices.
Additivity holds on the entire row, including the projection coefficients. -/
private theorem box (F : Row → ℤ) (add : ∀ x y, F (x+y)=F x+F y)
    (b : ℕ) (x : Fin 5 → ℕ) (bound : ∀ j, x j≤b) (U : ℤ)
    (limit : ∀ s : Fin 5 → Bool, |F (fun i => bit (s i))|≤U) :
    |F (fun i => (x i:ℤ))|≤(b:ℤ)*U := by
  induction b generalizing x with
  | zero =>
    have hx : (fun j => (x j:ℤ))=0 := by
      funext j
      simp [Nat.eq_zero_of_le_zero (bound j)]
    have h := add 0 0
    simp only [zero_add] at h
    have hz : F 0=0 := by omega
    simp [hx,hz]
  | succ b ih =>
    let s (j : Fin 5) := decide (0<x j)
    let y (j : Fin 5) := x j-1
    have split : (fun j => (x j:ℤ)) = (fun j => (y j:ℤ))+(fun j => bit (s j)) := by
      funext j
      by_cases h : 0<x j
      · simp [y,s,bit,ThermalKernelMinors.bit,h]
      · have hz : x j=0 := by omega
        simp [y,s,bit,ThermalKernelMinors.bit,hz]
    have hy := ih y (fun j => by dsimp [y]; have := bound j; omega)
    rw [split,add]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add hy (limit s)
      _ = ((b+1:ℕ):ℤ)*U := by push_cast; ring

/-- Bound for the true determinant at arbitrary bounded integer
valuation rows. The binary endpoint constant is attained. -/
theorem cofactor_bound (p q r : Fin 5 → ℕ) (bp bq br : ℕ)
    (hp : ∀ i, p i≤bp) (hq : ∀ i, q i≤bq) (hr : ∀ i, r i≤br) :
    |(cofactor (fun i => p i) (fun i => q i) (fun i => r i)).det| ≤
      4*(bp:ℤ)*bq*br := by
  rw [cofactor_reduction]
  calc
    _ ≤ (bp:ℤ)*((bq:ℤ)*((br:ℤ)*4)) := by
      refine box (fun x => volume x (fun i => q i) (fun i => r i)) ?_ bp p hp _ (fun s => ?_)
      · intro x y
        simp [volume,project,ThermalKernelMinors.determinant3]
        ring
      · refine box (fun x => volume (fun i => bit (s i)) x (fun i => r i)) ?_ bq q hq _ (fun u => ?_)
        · intro x y
          simp [volume,project,ThermalKernelMinors.determinant3]
          ring
        · refine box (fun x => volume (fun i => bit (s i)) (fun i => bit (u i)) x)
            ?_ br r hr _ (cube_upper s u)
          intro x y
          simp [volume,project,ThermalKernelMinors.determinant3]
          ring
    _ = _ := by ring

/-- Reintroducing independent signs on the five columns preserves the bound. -/
theorem signed_cofactor_bound (p q r : Fin 5 → ℕ) (s : Fin 5 → ℤ) (bp bq br : ℕ)
    (hp : ∀ i, p i≤bp) (hq : ∀ i, q i≤bq) (hr : ∀ i, r i≤br) (hs : ∀ i, |s i|=1) :
    |(cofactor (fun i => p i) (fun i => q i) (fun i => r i) * Matrix.diagonal s).det| ≤
      4*(bp:ℤ)*bq*br := by
  simpa [Matrix.det_mul,Matrix.det_diagonal,abs_mul,Finset.abs_prod,hs]
    using cofactor_bound p q r bp bq br hp hq hr

/-- A true five-by-six row system, with the column of A split off. A
Bézout certificate for its six counts forces A to divide the raw minor. -/
theorem primitive_count_dvd (M : Matrix (Fin 5) (Fin 5) ℤ) (x u c : Row) (A d : ℤ)
    (rows : M *ᵥ x+A • u=0) (primitive : d*A+∑ i, c i*x i=1) : A∣M.det := by
  have hx : M.cramer (M *ᵥ x)=M.det • x := by
    rw [M.cramer_eq_adjugate_mulVec,Matrix.mulVec_mulVec,
      Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
  have row := congrArg M.cramer rows
  rw [map_add,map_smul,map_zero,hx] at row
  have dvd (j : Fin 5) : A ∣ M.det*x j := by
    have h := congrFun row j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    refine ⟨-M.cramer u j, ?_⟩
    linarith only [h]
  have hsum : A ∣ ∑ j, c j*(M.det*x j) :=
    Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (dvd j) _
  have doubled : M.det=M.det*d*A+∑ j, c j*(M.det*x j) := by
    conv_lhs => rw [← mul_one M.det, ← primitive]
    rw [mul_add,Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  rw [doubled]
  exact dvd_add (dvd_mul_left A _) hsum

/-- The section of the height inequality supplied by the three smallest
possible distinct prime bases. -/
def heightBox (A : ℕ) := 4*Nat.log 2 A*Nat.log 3 A*Nat.log 5 A

private theorem height_mono : Monotone heightBox := by
  intro a b hab
  unfold heightBox
  gcongr

private theorem exp_dominates (n : ℕ) (hn : 13≤n) : 2*n^3<2^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => decide
  | succ k ih =>
    have step : 2*(13+k+1)^3 ≤ 2*(2*(13+k)^3) := by
      calc
        _ ≤ 2*(13+k+1)^3 + (2*k^3+72*k^2+852*k+3300) := Nat.le_add_right _ _
        _ = _ := by ring
    calc
      2*(13+(k+1))^3 = 2*(13+k+1)^3 := by ring
      _ ≤ 2*(2*(13+k)^3) := step
      _ < 2*2^(13+k) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2^(13+(k+1)) := by rw [←pow_succ']; congr 1

/-- The sharpened five-column inequality itself already supplies the
starting point of the finite monotone recursion. -/
theorem coarse_from_box (A : ℕ) (bound : A≤heightBox A) : A<8192 := by
  by_cases hz : A=0
  · omega
  let B := Nat.log 2 A
  have L3 : Nat.log 3 A ≤ B := Nat.log_anti_left (by decide) (by decide)
  have L5 : 2*Nat.log 5 A ≤ B := by
    apply Nat.le_log_of_pow_le (by decide : 1<2)
    calc
      2^(2*Nat.log 5 A) = 4^(Nat.log 5 A) := by rw [pow_mul]; norm_num
      _ ≤ 5^(Nat.log 5 A) := Nat.pow_le_pow_left (by decide) _
      _ ≤ A := Nat.pow_log_le_self 5 hz
  have small : heightBox A ≤ 2*B^3 := by
    unfold heightBox
    change 4*B*Nat.log 3 A*Nat.log 5 A ≤ _
    calc
      _ = 2*B*Nat.log 3 A*(2*Nat.log 5 A) := by ring
      _ ≤ 2*B*B*B := by gcongr
      _ = _ := by ring
  have b12 : B<13 := by
    by_contra! big
    exact (exp_dominates B big).not_ge ((Nat.pow_log_le_self 2 hz).trans (bound.trans small))
  exact Nat.lt_pow_of_log_lt (by decide : 1<2) b12

theorem rank_three_height (A : ℕ) (coarse : A<8192) (cofactor_bound : A≤heightBox A) :
    A≤864 := by
  have h0 : A ≤ 8191 := by omega
  have h1 := cofactor_bound.trans (height_mono h0)
  have h2 := cofactor_bound.trans (height_mono h1)
  have h3 := cofactor_bound.trans (height_mono h2)
  have values : heightBox 8191=1920 ∧ heightBox 1920=960 ∧
      heightBox 960=864 ∧ heightBox 864=864 := by decide +kernel
  simpa only [values.1, values.2.1, values.2.2.1] using h3

/-- Ordered distinct pivot primes supply the bounds at 2, 3 and 5 even
when the support contains other primes. -/
theorem ordered_box (A p q r : ℕ) (hp : p.Prime) (hr : r.Prime) (pq : p<q) (qr : q<r) :
    4*Nat.log p A*Nat.log q A*Nat.log r A ≤ heightBox A := by
  have bp := hp.two_le
  have bq : 3≤q := by omega
  have r4 : r≠4 := by intro h; subst r; norm_num at hr
  have br : 5≤r := by omega
  unfold heightBox
  have one := Nat.log_anti_left (n:=A) (by decide : 1<2) bp
  have two := Nat.log_anti_left (n:=A) (by decide : 1<3) bq
  have three := Nat.log_anti_left (n:=A) (by decide : 1<5) br
  gcongr

def signed (x y z : Fin 5 → ℕ) (s : Row) : Matrix (Fin 5) (Fin 5) ℤ :=
  cofactor (fun i => x i) (fun i => y i) (fun i => z i) * Matrix.diagonal s

/-- The actual retained five-by-five matrix, omitting the column of A.
No constant in the sharpened reduction is supplied as an assumption. -/
theorem rank_three_certificate (A p q r : ℕ) (x y z : Fin 5 → ℕ) (s u v c : Row) (d : ℤ)
    (hp : p.Prime) (hr : r.Prime) (pq : p<q) (qr : q<r)
    (hx : ∀ j, x j≤Nat.log p A) (hy : ∀ j, y j≤Nat.log q A)
    (hz : ∀ j, z j≤Nat.log r A) (hs : ∀ j, |s j|=1)
    (rows : (signed x y z s) *ᵥ v + (A:ℤ) • u=0)
    (primitive : d*A+∑ i, c i*v i=1) (nonsingular : (signed x y z s).det≠0) :
    A≤864 := by
  have div := primitive_count_dvd (signed x y z s) v u c A d rows primitive
  have nd : A ∣ (signed x y z s).det.natAbs := Int.natAbs_dvd_natAbs.mpr div
  have lower := Nat.le_of_dvd (Int.natAbs_pos.mpr nonsingular) nd
  have upper := signed_cofactor_bound x y z s _ _ _ hx hy hz hs
  change |(signed x y z s).det| ≤ _ at upper
  rw [← Int.natCast_natAbs] at upper
  have out : (signed x y z s).det.natAbs ≤ 4*Nat.log p A*Nat.log q A*Nat.log r A := by
    exact_mod_cast upper
  have bound := lower.trans (out.trans (ordered_box A p q r hp hr pq qr))
  exact rank_three_height A (coarse_from_box A bound) bound

def valuationRow (n : Fin 5 → ℕ) (p : ℕ) : Fin 5 → ℕ := fun j => (n j).factorization p

def signs : Row := ![1,1,1,-1,-1]

def rawCofactor (n : Fin 5 → ℕ) (p q r : ℕ) :=
  signed (valuationRow n p) (valuationRow n q) (valuationRow n r) signs

private theorem val_bound (n : Fin 5 → ℕ) (A p : ℕ) (hp : p.Prime)
    (pos : ∀ j, 0<n j) (largest : ∀ j, n j≤A) (j : Fin 5) :
    valuationRow n p j ≤ Nat.log p A :=
  Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd (pos j) (Nat.ordProj_dvd _ _)).trans (largest j))

private theorem mass_val (x y z p : ℕ) (hx : x≠0) (hy : y≠0) (hz : z≠0) :
    (x^x*y^y*z^z).factorization p =
      x*x.factorization p+y*y.factorization p+z*z.factorization p := by
  simp [Nat.factorization_mul (mul_ne_zero (pow_ne_zero x hx) (pow_ne_zero y hy))
    (pow_ne_zero z hz),Nat.factorization_mul (pow_ne_zero x hx) (pow_ne_zero y hy),
    Nat.factorization_pow]

/-- Actual five rows follow from normalization, energy and equality of the
two integer power products. The omitted count is the first on the right. -/
theorem raw_rows (n : Fin 5 → ℕ) (A p q r : ℕ) (hn : ∀ i, 0<n i) (hA : 0<A)
    (mass : n 0+n 1+n 2=A+n 3+n 4) (energy : n 1+2*n 2=n 3+2*n 4)
    (entropy : (n 0)^(n 0)*(n 1)^(n 1)*(n 2)^(n 2)=A^A*(n 3)^(n 3)*(n 4)^(n 4)) :
    rawCofactor n p q r *ᵥ (fun j => (n j:ℤ)) +
      (A:ℤ) • ![-1,0,-(A.factorization p:ℤ),-(A.factorization q:ℤ),-(A.factorization r:ℤ)]=0 := by
  have vrow (l : ℕ) :
      (n 0:ℤ)*(n 0).factorization l+n 1*(n 1).factorization l+n 2*(n 2).factorization l =
      (A:ℤ)*A.factorization l+n 3*(n 3).factorization l+n 4*(n 4).factorization l := by
    have eqn := congrArg (fun a : ℕ => a.factorization l) entropy
    change ((n 0)^(n 0)*(n 1)^(n 1)*(n 2)^(n 2)).factorization l=
      (A^A*(n 3)^(n 3)*(n 4)^(n 4)).factorization l at eqn
    rw [mass_val _ _ _ _ (hn 0).ne' (hn 1).ne' (hn 2).ne',
      mass_val _ _ _ _ hA.ne' (hn 3).ne' (hn 4).ne'] at eqn
    exact_mod_cast eqn
  have mass' : (n 0:ℤ)+n 1+n 2=A+n 3+n 4 := by exact_mod_cast mass
  have en' : (n 1:ℤ)+2*n 2=n 3+2*n 4 := by exact_mod_cast energy
  funext j
  fin_cases j <;> simp [rawCofactor,signed,cofactor,Matrix.mulVec,dotProduct,
    sum_five,Matrix.mul_diagonal,signs,valuationRow]
  · linarith only [mass']
  · linarith only [en']
  · nlinarith only [vrow p]
  · nlinarith only [vrow q]
  · nlinarith only [vrow r]


/-- A primitive equal-energy, equal-product pair with the designated
nonsingular raw cofactor has largest count at most 864. Normalization and
the power product supply the rows, and the initial height needs no cap. -/
theorem raw_height (n : Fin 5 → ℕ) (A p q r : ℕ) (c : Row) (d : ℤ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p<q) (qr : q<r)
    (hn : ∀ j, 0<n j) (hA : 0<A) (largest : ∀ j, n j≤A)
    (mass : n 0+n 1+n 2=A+n 3+n 4) (energy : n 1+2*n 2=n 3+2*n 4)
    (entropy : (n 0)^(n 0)*(n 1)^(n 1)*(n 2)^(n 2)=A^A*(n 3)^(n 3)*(n 4)^(n 4))
    (primitive : d*A+∑ i, c i*(n i:ℤ)=1) (nonsingular : (rawCofactor n p q r).det≠0) :
    A≤864 := by
  apply rank_three_certificate A p q r (valuationRow n p) (valuationRow n q) (valuationRow n r)
    signs ![-1,0,-(A.factorization p:ℤ),-(A.factorization q:ℤ),-(A.factorization r:ℤ)]
    (fun j => (n j:ℤ)) c d hp hr pq qr
    (val_bound n A p hp hn largest) (val_bound n A q hq hn largest)
    (val_bound n A r hr hn largest) _ (raw_rows n A p q r hn hA mass energy entropy)
    primitive nonsingular
  intro i
  fin_cases i <;> decide +kernel

end ThermalRankThree

#print axioms ThermalRankThree.cofactor_reduction
#print axioms ThermalRankThree.cube_upper
#print axioms ThermalRankThree.cube_attains_four
#print axioms ThermalRankThree.rank_three_certificate
#print axioms ThermalRankThree.raw_height
