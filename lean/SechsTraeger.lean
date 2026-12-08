import ZPrimstuetze

/-! Support restrictions for pairwise distinct endpoint classes. -/
namespace SechsNetz
open Vierstern Vierstern.Pfad FuenfAnker FuenfPopulation Eigenuhr.AussenZ

def Sechs (r : Raw) : Prop := ∀ e f, SameClass r e f → e=f

def Aktiv (r : Raw) (p : ℕ) : Prop := dx r p ≠ 0 ∨ dy r p ≠ 0 ∨ dz r p ≠ 0

private theorem nummer_eindeutig : ∀ i j : E, (ende i).axis=(ende j).axis →
    (ende i).high=(ende j).high → i=j := by decide +kernel

private theorem masken : ∀ a A v b c w : Bool,
    let M : E → Bool := ![a,A,v,b,c,w]
    ¬(a=true ∧ A=true) → ¬(v=true ∧ b=true) → ¬(c=true ∧ w=true) →
    (∃ i : E, M i=true) →
    ((a=true ∨ A=true) ∧ (v=true ∨ b=true) ∧ (c=true ∨ w=true)) ∨
    (∃ i j : E, i≠j ∧ M i=true ∧ ∀ k:E, k≠i → k≠j → M k=false) := by
  decide +kernel

private theorem endwahl {p l h : ℕ} (hit : p∣l ∨ p∣h) (no : ¬(p∣l ∧ p∣h)) :
    ∃ k : Bool, p∣center k l h ∧ ¬p∣leaf k l h := by
  rcases hit with low|high
  · exact ⟨false,low,fun hh => no ⟨low,hh⟩⟩
  · exact ⟨true,high,fun ll => no ⟨ll,high⟩⟩

theorem traegerdreieck {r : Raw} (o : Ordered r) (e : EqualProduct r) (six : Sechs r)
    {p : ℕ} (pp : p.Prime) (odd : 2<p) (nt : ¬p∣r.t) (active : Aktiv r p) :
    ∃ s : Arms, (p∣X r s ∧ p∣Y r s ∧ p∣Z r s) ∧
                  (¬p∣Lx r s) ∧ (¬p∣Ly r s) ∧ (¬p∣Lz r s) := by
  let M (i:E) := decide (p ∣ rawValue r (ende i))
  have rel : ![M 0,M 1,M 2,M 3,M 4,M 5] = M := by funext i; fin_cases i <;> rfl
  have x : ¬(p∣r.a ∧ p∣A r) := fun ⟨h,k⟩ => nt ((Nat.dvd_add_right h).mp k)
  have no2 : ¬p∣2 := fun h => (Nat.not_le_of_gt odd) (Nat.le_of_dvd (by decide) h)
  have y : ¬(p∣r.v ∧ p∣b r) := fun ⟨h,k⟩ =>
    nt ((pp.dvd_mul.mp ((Nat.dvd_add_right h).mp k)).resolve_left no2)
  have z : ¬(p∣r.c ∧ p∣w r) := fun ⟨h,k⟩ => nt ((Nat.dvd_add_right h).mp k)
  have mx : ¬(M 0=true ∧ M 1=true) := by simpa only [M,decide_eq_true_eq] using x
  have my : ¬(M 2=true ∧ M 3=true) := by simpa only [M,decide_eq_true_eq] using y
  have mz : ¬(M 4=true ∧ M 5=true) := by simpa only [M,decide_eq_true_eq] using z
  have anyHit : ∃ i:E, M i=true := by
    by_contra! h
    have off (i:E) : ¬p∣rawValue r (ende i) := fun v => h i (decide_eq_true v)
    have h0 := vp_zero (off 0)
    have h1 := vp_zero (off 1)
    have h2 := vp_zero (off 2)
    have h3 := vp_zero (off 3)
    have h4 := vp_zero (off 4)
    have h5 := vp_zero (off 5)
    change vp p r.a=0 at h0
    change vp p (A r)=0 at h1
    change vp p r.v=0 at h2
    change vp p (b r)=0 at h3
    change vp p r.c=0 at h4
    change vp p (w r)=0 at h5
    simp [Aktiv,dx,dy,dz,h0,h1,h2,h3,h4,h5] at active
  have branches := masken (M 0) (M 1) (M 2) (M 3) (M 4) (M 5)
    mx my mz (rel ▸ anyHit)
  rcases branches with ⟨xx,yy,zz⟩|⟨i,j,ne,on,off⟩
  · simp only [M,decide_eq_true_eq] at xx yy zz
    obtain ⟨i,hi,oi⟩ := endwahl xx x
    obtain ⟨j,hj,oj⟩ := endwahl yy y
    obtain ⟨k,hk,ok⟩ := endwahl zz z
    exact ⟨⟨i,j,k⟩,⟨hi,hj,hk⟩,oi,oj,ok⟩
  · rw [rel] at on off
    have cls := zweipunkttraeger o e pp ne (of_decide_eq_true on)
      (fun k ki kj => of_decide_eq_false (off k ki kj))
    have same := six _ _ cls
    exact False.elim (ne (nummer_eindeutig i j (congrArg Endpoint.axis same)
      (congrArg Endpoint.high same)))

#print axioms traegerdreieck
end SechsNetz
