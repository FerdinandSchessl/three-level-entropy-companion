import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-! The common affine line determined by mass and energy. -/
namespace AffineNormierung

abbrev I := Fin 4

def gcd4 (u : I → ℕ) := Finset.univ.gcd u

theorem gcd4_dvd (u : I → ℕ) (i : I) : gcd4 u ∣ u i :=
  Finset.gcd_dvd (Finset.mem_univ i)

theorem dvd_gcd4 {a : ℕ} {u : I → ℕ} (h : ∀ i, a∣u i) : a∣gcd4 u :=
  Finset.dvd_gcd fun i _ => h i

theorem gcd4_pos {u : I → ℕ} {i : I} (h : 0<u i) : 0<gcd4 u := by
  by_contra! no
  have div := gcd4_dvd u i
  rw [show gcd4 u=0 by omega,Nat.zero_dvd] at div
  omega

theorem gcd4_scaled (k : ℕ) (u : I → ℕ) : gcd4 (fun i => k*u i) = k*gcd4 u := by
  simpa only [gcd4,normalize_eq] using
    (Finset.gcd_mul_left (s := Finset.univ) (f := u) (a := k))

def primitive (u : I → ℕ) (i : I) := u i/gcd4 u

theorem recover (u : I → ℕ) (i : I) : gcd4 u*primitive u i = u i :=
  Nat.mul_div_cancel' (gcd4_dvd u i)

theorem primitive_gcd {u : I → ℕ} {i : I} (h : 0<u i) :
    gcd4 (primitive u)=1 :=
  Finset.gcd_div_eq_one (Finset.mem_univ i) h.ne'

theorem common_one {u : I → ℕ} {i : I} (h : 0<u i) (d : ℕ)
    (dvd : ∀ j, d∣primitive u j) : d=1 := by
  have hh := dvd_gcd4 dvd
  rw [primitive_gcd h] at hh
  exact Nat.eq_one_of_dvd_one hh

theorem primitive_strict {v : I → ℕ} (h : StrictMono v) : StrictMono (primitive v) := by
  intro i j ij
  have less := h ij
  rw [← recover v i,← recover v j] at less
  exact Nat.lt_of_mul_lt_mul_left less

theorem affine {V o : I → ℕ} {t : ℕ} (Vpos : ∀ i,0<V i) (Vmono : StrictMono V)
    (o0 : o 0=0) (omono : StrictMono o) (tpos : 0<t)
    (relation : ∀ i,V i=V 0+t*o i) :
    ∃ P D : ℕ, 0<P ∧ 0<D ∧ P.Coprime D ∧
      (∀ i, primitive V i=P+D*primitive o i) ∧
      StrictMono (primitive V) ∧ StrictMono (primitive o) ∧
      primitive o 0=0 ∧ gcd4 (primitive o)=1 ∧ gcd4 (primitive V)=1 := by
  have top := omono (show (0:I)<3 by decide)
  have o3 : 0<o 3 := by omega
  have gp := gcd4_pos (Vpos 0)
  have hp := gcd4_pos o3
  have dv (i : I) : gcd4 V ∣ t*o i := by
    have h := gcd4_dvd V i
    rw [relation i, Nat.dvd_add_right (gcd4_dvd V 0)] at h
    exact h
  have common := dvd_gcd4 dv
  rw [gcd4_scaled] at common
  obtain ⟨D,hD⟩ := common
  let P := primitive V 0
  have ppos : 0<P := by
    have z := recover V 0
    change (gcd4 V)*P=V 0 at z
    exact Nat.pos_of_mul_pos_left (z.symm ▸ Vpos 0)
  have dpos : 0<D := Nat.pos_of_mul_pos_left (hD ▸ Nat.mul_pos tpos hp)
  have aff (i : I) : primitive V i=P+D*primitive o i := by
    apply Nat.eq_of_mul_eq_mul_left gp
    calc
      gcd4 V*primitive V i = V i := recover _ _
      _ = V 0+t*o i := relation _
      _ = gcd4 V*P + t*(gcd4 o*primitive o i) := by rw [recover V 0,recover o i]
      _ = gcd4 V*(P+D*primitive o i) := by rw [← mul_assoc t,hD]; ring
  have cop : P.Coprime D := by
    apply common_one (Vpos 0)
    intro i
    rw [aff i]
    exact dvd_add (Nat.gcd_dvd_left P D) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right P D) _)
  refine ⟨P,D,ppos,dpos,cop,aff,primitive_strict Vmono,primitive_strict omono,?_,
    primitive_gcd o3,primitive_gcd (Vpos 0)⟩
  simp [primitive,o0]

end AffineNormierung
