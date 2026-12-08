import SternRoh
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Shannon entropy and equality of integer products. -/
namespace Vierklassen.Entropie
def normiert {d : ℕ} (n : Fin d → ℕ) (N : ℕ) (i : Fin d) : ℚ := (n i : ℚ)/N

noncomputable def entropie {d : ℕ} (s : Fin d → ℚ) : ℝ :=
  -∑ i, (s i : ℝ) * Real.log (s i)

def produkt {d : ℕ} (n : Fin d → ℕ) : ℕ := ∏ i, n i ^ n i

theorem entropie_aus_produkt {d N : ℕ} {n : Fin d → ℕ}
    (pos : ∀ i, 0 < n i) (hN : 0 < N) (masse : ∑ i, n i = N) :
    entropie (normiert n N) = Real.log N - Real.log (produkt n) / N := by
  have nR (i : Fin d) : (n i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pos i).ne'
  have nTot : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have total : ∑ i, (n i : ℝ) = N := by exact_mod_cast masse
  have prodlog : Real.log (produkt n) = ∑ i, (n i : ℝ)*Real.log (n i) := by
    simp only [produkt, Nat.cast_prod, Nat.cast_pow]
    rw [Real.log_prod (fun i _ => pow_ne_zero _ (nR i))]
    simp only [Real.log_pow]
  simp only [entropie,normiert,Rat.cast_div,Rat.cast_natCast,Real.log_div (nR _) nTot]
  rw [prodlog]
  have point (i : Fin d) :
      ((n i : ℝ)/N)*(Real.log (n i)-Real.log N) =
      ((n i : ℝ)*Real.log (n i)-(n i : ℝ)*Real.log N)/N := by ring
  simp only [point, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, total]
  field_simp
  ring

theorem entropie_iff_produkt {d N : ℕ} {a b : Fin d → ℕ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hN : 0 < N)
    (ma : ∑ i, a i = N) (mb : ∑ i, b i = N) :
    entropie (normiert a N) = entropie (normiert b N) ↔ produkt a = produkt b := by
  rw [entropie_aus_produkt ha hN ma, entropie_aus_produkt hb hN mb]
  constructor
  · intro eq
    have logEq : Real.log (produkt a) = Real.log (produkt b) := by
      have same : Real.log (produkt a)/N = Real.log (produkt b)/N := by linarith only [eq]
      exact (div_left_inj' (Nat.cast_ne_zero.mpr hN.ne' : (N : ℝ) ≠ 0)).mp same
    have pa : 0 < produkt a := Finset.prod_pos (fun i _ => pow_pos (ha i) _)
    have pb : 0 < produkt b := Finset.prod_pos (fun i _ => pow_pos (hb i) _)
    exact_mod_cast Real.log_injOn_pos (by change (0:ℝ) < (produkt a:ℝ); exact_mod_cast pa)
      (by change (0:ℝ) < (produkt b:ℝ); exact_mod_cast pb) logEq
  · intro eq
    rw [eq]

def links (r : Vierstern.Raw) : Fin 3 → ℕ := ![r.a,r.v+2*r.t,r.c]
def rechts (r : Vierstern.Raw) : Fin 3 → ℕ := ![r.a+r.t,r.v,r.c+r.t]
def masse (r : Vierstern.Raw) : ℕ := r.a + (r.v+2*r.t) + r.c

theorem entropie_iff_rohgleichheit {r : Vierstern.Raw} (ord : Vierstern.Ordered r) :
    entropie (normiert (links r) (masse r)) = entropie (normiert (rechts r) (masse r)) ↔
      Vierstern.EqualProduct r := by
  have ⟨ht,hc,hv,ha⟩ := ord
  unfold Vierstern.w at hv
  unfold Vierstern.b at ha
  have L (i : Fin 3) : 0 < links r i := by fin_cases i <;> simp [links] <;> omega
  have R (i : Fin 3) : 0 < rechts r i := by fin_cases i <;> simp [rechts] <;> omega
  have massL : ∑ i, links r i = masse r := by simp [links, masse, Fin.sum_univ_three,add_assoc]
  have massR : ∑ i, rechts r i = masse r := by simp [rechts, masse, Fin.sum_univ_three]; omega
  have massPos : 0 < masse r := by unfold masse; omega
  simpa [produkt,links,rechts,Fin.prod_univ_three,Vierstern.EqualProduct,Vierstern.A,Vierstern.b,Vierstern.w,mul_assoc] using
    entropie_iff_produkt L R massPos massL massR

#print axioms entropie_iff_rohgleichheit
end Vierklassen.Entropie
