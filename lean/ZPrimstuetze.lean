import ZPrimprofil

/-! Prime support and central divisibility. -/
namespace Eigenuhr.AussenZ
open Vierstern Vierstern.Pfad FuenfAnker FuenfPopulation

private def vorzeichen : E → ℤ := ![-1,1,1,-1,-1,1]
private def koeff (r : Raw) (l : ℕ) (i : E) : ℚ :=
  (vorzeichen i : ℚ)*(vp l (rawValue r (ende i)) : ℚ)

private theorem ebene_primzeile {r : Raw} {x y z t : ℚ}
    (v : InPlane r x y z t) (l : ℕ) :
    ∑ i : E, koeff r l i * eval (ende i) x y z t = 0 := by
  have row := v l
  simp [Fin.sum_univ_succ,koeff,vorzeichen,ende,rawValue,eval,μ,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two]
  linear_combination row

theorem zweipunkttraeger {r : Raw} (o : Ordered r) (ent : EqualProduct r)
    {l : ℕ} (lp : l.Prime) {i j : E} (ij : i≠j)
    (hit : l ∣ rawValue r (ende i))
    (cover : ∀ k : E, k≠i → k≠j → ¬l ∣ rawValue r (ende k)) :
    SameClass r (ende i) (ende j) := by
  have si : (vorzeichen i:ℚ)≠0 := by fin_cases i <;> decide
  have vi : 0<vp l (rawValue r (ende i)) := vp_pos lp (raw_pos o _).ne' hit
  have ci : koeff r l i ≠ 0 := mul_ne_zero si (by exact_mod_cast vi.ne')
  have row (x y z h : ℚ) (v : InPlane r x y z h) :
      koeff r l i * eval (ende i) x y z h + koeff r l j * eval (ende j) x y z h = 0 := by
    let f (u : E) := koeff r l u * eval (ende u) x y z h
    have sum_eq : ∑ k ∈ ({i,j} : Finset E), f k = ∑ k : E, f k := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ outside
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at outside
      simp [f,koeff,vp_zero (cover k outside.1 outside.2)]
    simpa [f,Finset.sum_pair ij] using sum_eq.trans (ebene_primzeile v l)
  let a := -koeff r l j/koeff r l i
  have form (x y z h : ℚ) (v : InPlane r x y z h) :
      eval (ende i) x y z h = a*eval (ende j) x y z h := by
    dsimp [a]
    field_simp
    linear_combination row x y z h v
  have raw := form (r.a:ℚ) (r.v:ℚ) (r.c:ℚ) (r.t:ℚ) (raw_in_plane o ent)
  rw [eval_raw,eval_raw] at raw
  have vp₁ : (0:ℚ)<rawValue r (ende i) := by exact_mod_cast raw_pos o _
  have vp₂ : (0:ℚ)≤rawValue r (ende j) := by positivity
  exact ⟨a,pos_of_mul_pos_left (raw ▸ vp₁) vp₂,form⟩

private theorem deckung_tabelle : ∀ (x y a b c d e f : Bool),
    let M : E → Bool := ![a,b,c,d,e,f]
    M (xIndex x)=false → M (yIndex y)=false →
    ¬(M (xIndex (!x))=true ∧ M (yIndex (!y))=true) →
    (e=true ∧ f=true → M (xIndex (!x))=false ∧ M (yIndex (!y))=false) →
    (∃ k, M k=true) → ∃ i j, i≠j ∧ M i=true ∧
      ¬partition (xIndex x,yIndex y) i j ∧ ∀ k, k≠i → k≠j → M k=false := by
  unfold partition
  decide +kernel

private theorem duenne_deckung (x y : Bool) (M : E → Bool)
    (x0 : M (xIndex x)=false) (y0 : M (yIndex y)=false)
    (one : ¬(M (xIndex (!x))=true ∧ M (yIndex (!y))=true))
    (two : M 4=true ∧ M 5=true → M (xIndex (!x))=false ∧ M (yIndex (!y))=false)
    (any : ∃ k, M k=true) :
    ∃ i j, i≠j ∧ M i=true ∧ ¬partition (xIndex x,yIndex y) i j ∧
       ∀ k, k≠i → k≠j → M k=false := by
  have whole : ![M 0,M 1,M 2,M 3,M 4,M 5] = M := by funext k; fin_cases k <;> rfl
  have d := deckung_tabelle x y (M 0) (M 1) (M 2) (M 3) (M 4) (M 5)
  dsimp only at d
  rw [whole] at d
  exact d x0 y0 one two any

def restfaktor (m n : ℕ) (x y : Bool) : ℕ := if x=y then 2*m-n else 2*m+n

theorem blattgleichung {r : Raw} (s : Axis → Bool) {g m n : ℕ}
    (xc : selected r s 0=g*m) (yc : selected r s 1=g*n) (mn : n<m) :
    2*(opposite r s 0:ℤ) - (if s 0=s 1 then 1 else -1 : ℤ)*(opposite r s 1:ℤ) =
      (g:ℤ)*(restfaktor m n (s 0) (s 1):ℕ) := by
  have x : (selected r s 0:ℤ)=(g:ℤ)*m := by exact_mod_cast xc
  have y : (selected r s 1:ℤ)=(g:ℤ)*n := by exact_mod_cast yc
  have nn : n≤2*m := by omega
  cases ex : s 0 <;> cases ey : s 1 <;>
    simp [selected,opposite,ex,ey,rawValue,A,b,restfaktor,Nat.cast_sub nn] at x y ⊢ <;>
    nlinarith only [x,y]

theorem stufenrest {l u d : ℕ} (e : Bool) (ld : l ∣ d) :
    l ∣ leaf e u (u+d) ↔ l ∣ center e u (u+d) := by
  cases e <;> simp [leaf,center,Nat.dvd_add_left ld]

theorem primtraeger_z {r : Raw} {p q l g m n : ℕ} (o : Ordered r) (prim : Primitive r)
    (h : EqualProduct r) (rank : RankTwo r p q) (s : Axis → Bool) (lage : EchteZLage r s)
    (xc : selected r s 0=g*m) (yc : selected r s 1=g*n)
    (mn : n<m) (cop : m.Coprime n) (lp : l.Prime)
    (k : E) (hit : l ∣ rawValue r (ende k)) :
    l ∣ 2*m*n*restfaktor m n (s 0) (s 1) := by
  by_contra forbidden
  have f := forbidden
  simp only [lp.dvd_mul,not_or] at f
  have ltwo : l≠2 := by intro hh; subst l; exact f.1.1.1 (dvd_refl _)
  have ng : ¬l ∣ g := by
    intro lg
    by_cases lt : l ∣ r.t
    · have prof := GemeinsamePrimstelle.profil_aus_rohdaten o prim h rank s
        (verbundene_klassen lage) xc yc mn cop lp lg lt
      have gp : g≠0 := left_ne_zero_of_mul (show 0<g*n from yc ▸ raw_pos o ⟨1,s 1⟩).ne'
      have plus := vp_pos lp gp lg
      have v0 := vp_zero f.1.1.2
      omega
    · exact f.1.2 (ungerades_primprofil o h rank s lage xc yc mn cop lp ltwo lg lt).2.1
  have nx : ¬l ∣ selected r s 0 := by rw [xc,lp.dvd_mul]; exact not_or.mpr ⟨ng,f.1.1.2⟩
  have ny : ¬l ∣ selected r s 1 := by rw [yc,lp.dvd_mul]; exact not_or.mpr ⟨ng,f.1.2⟩
  have notboth : ¬(l ∣ opposite r s 0 ∧ l ∣ opposite r s 1) := by
    rintro ⟨fx,gy⟩
    have K := blattgleichung s xc yc mn
    have dx : (l:ℤ) ∣ (opposite r s 0:ℤ) := by exact_mod_cast fx
    have dy : (l:ℤ) ∣ (opposite r s 1:ℤ) := by exact_mod_cast gy
    have div := dvd_sub (dvd_mul_of_dvd_right dx (2:ℤ))
      (dvd_mul_of_dvd_right dy (if s 0=s 1 then 1 else -1 : ℤ))
    rw [K] at div
    have nat : l ∣ g*restfaktor m n (s 0) (s 1) := by exact_mod_cast div
    exact f.2 ((lp.dvd_mul.mp nat).resolve_left ng)
  have twounits (lc : l ∣ r.c) (lw : l ∣ w r) :
      ¬l ∣ opposite r s 0 ∧ ¬l ∣ opposite r s 1 := by
    have lt : l ∣ r.t := (Nat.dvd_add_right lc).mp lw
    have ld : l ∣ 2*r.t := dvd_mul_of_dvd_right lt _
    rw [opposite_eq,opposite_eq]
    rw [select_eq] at nx ny
    exact ⟨fun d => nx ((stufenrest (s 0) lt).mp d),fun d => ny ((stufenrest (s 1) ld).mp d)⟩
  let M (u : E) : Bool := decide (l ∣ rawValue r (ende u))
  have b0 : M (xIndex (s 0))=false := by simpa [M,endeX,selected] using nx
  have b1 : M (yIndex (s 1))=false := by simpa [M,endeY,selected] using ny
  have leaves : ¬(M (xIndex (!(s 0)))=true ∧ M (yIndex (!(s 1)))=true) := by
    simpa [M,endeX,endeY,opposite] using notboth
  have twins : M 4=true ∧ M 5=true →
      M (xIndex (!(s 0)))=false ∧ M (yIndex (!(s 1)))=false := by
    change decide (l ∣ r.c)=true ∧ decide (l ∣ w r)=true → _
    simpa [M,endeX,endeY,opposite] using (fun z : l ∣ r.c ∧ l ∣ w r => twounits z.1 z.2)
  have yes : ∃ u, M u=true := ⟨k,by simpa [M] using hit⟩
  obtain ⟨i,j,ij,bi,nonpart,out⟩ := duenne_deckung _ _ M b0 b1 leaves twins yes
  have cv (u : E) (ui : u≠i) (uj : u≠j) : ¬l ∣ rawValue r (ende u) := by
    simpa [M] using out u ui uj
  exact nonpart ((lage i j).mp (zweipunkttraeger o h lp ij (by simpa [M] using bi) cv))

#print axioms zweipunkttraeger
#print axioms primtraeger_z
end Eigenuhr.AussenZ
