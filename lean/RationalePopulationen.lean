import RohEntropie
import AffineNormierung

/-! Unique primitive raw representatives of rational populations. -/
namespace Vierklassen.Populationen
open Vierstern Entropie

abbrev Zustand := Fin 3 → ℚ
def passiv (P : Zustand) : Prop := 0<P 2 ∧ P 2<P 1 ∧ P 1<P 0
def normiert1 (P : Zustand) : Prop := ∑ i,P i=1
def energie (P : Zustand) : ℚ := P 1+2*P 2
def dargestellt (P Q : Zustand) (r : Raw) : Prop :=
  P=normiert (links r) (masse r) ∧ Q=normiert (rechts r) (masse r)

private theorem primitive_direction (f : Fin 4 → ℚ) (pos : ∀i,0<f i) :
    ∃ v : Fin 4 → ℕ, ∃ k : ℚ, 0<k ∧ (∀ i,0<v i) ∧ (∀ i, f i=k*v i) ∧
      (∀ n : ℕ,(∀ i,n ∣ v i) → n=1) := by
  let N := ∏ i, (f i).den
  have Np : 0<N := Finset.prod_pos fun i _ => (f i).den_pos
  have nq (i : Fin 4) : ∃ v : ℕ, (v:ℚ)=N*f i := by
    obtain ⟨a,ha⟩ : (f i).den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    refine ⟨(f i).num.toNat*a,?_⟩
    have nu := (Rat.num_nonneg).mpr (pos i).le
    have nr : (((f i).num.toNat:ℕ):ℚ) = ((f i).num:ℚ) := by exact_mod_cast Int.toNat_of_nonneg nu
    have dn : ((f i).den:ℚ)≠0 := Nat.cast_ne_zero.mpr (f i).den_nz
    have eval := (div_eq_iff dn).mp (f i).num_div_den
    rw [Nat.cast_mul,nr,eval,ha,Nat.cast_mul]
    ring
  choose u hu using nq
  have up (i : Fin 4) : 0<u i := by
    exact_mod_cast (show (0:ℚ)<u i by rw [hu i]; exact mul_pos (by exact_mod_cast Np) (pos i))
  let G := AffineNormierung.gcd4 u
  have Gp : 0<G := AffineNormierung.gcd4_pos (up 0)
  let v := AffineNormierung.primitive u
  refine ⟨v,(G:ℚ)/N,div_pos (by exact_mod_cast Gp) (by exact_mod_cast Np),?_,?_,?_⟩
  · intro i
    have eqn : G*v i=u i := AffineNormierung.recover u i
    exact Nat.pos_of_mul_pos_left (eqn.symm ▸ up i)
  · intro i
    have eqn : (G:ℚ)*(v i:ℚ)=(u i:ℚ) := by exact_mod_cast AffineNormierung.recover u i
    have nz : (N:ℚ)≠0 := Nat.cast_ne_zero.mpr Np.ne'
    field_simp [nz]
    linear_combination -(eqn.trans (hu i))
  · exact AffineNormierung.common_one (up 0)

private theorem oriented {P Q : Zustand} (pp : passiv P) (pq : passiv Q)
    (mp : normiert1 P) (mq : normiert1 Q) (en : energie P=energie Q) (rise : P 0 < Q 0) :
    ∃ r : Raw, Ordered r ∧ Primitive r ∧ dargestellt P Q r := by
  change P 1+2*P 2=Q 1+2*Q 2 at en
  simp only [normiert1,Fin.sum_univ_three] at mp mq
  let d := Q 0-P 0
  have dpos : 0<d := sub_pos.mpr rise
  have outer : Q 2=P 2+d := by dsimp [d]; linarith only [en,mp,mq]
  have mid : P 1=Q 1+2*d := by dsimp [d]; linarith only [en,mp,mq]
  let f : Fin 4 → ℚ := ![P 0,Q 1,P 2,d]
  have fp (i : Fin 4) : 0<f i := by
    obtain ⟨p2,p1,p0⟩ := pp
    obtain ⟨q2,q1,_⟩ := pq
    fin_cases i
    · exact p2.trans (p1.trans p0)
    · exact q2.trans q1
    · exact p2
    · exact dpos
  obtain ⟨v,k,kp,_,rel,prime⟩ := primitive_direction f fp
  let r : Raw := ⟨v 0,v 1,v 2,v 3⟩
  have ax : P 0=k*r.a := rel 0
  have vy : Q 1=k*r.v := rel 1
  have cz : P 2=k*r.c := rel 2
  have tt : d=k*r.t := rel 3
  have by' : P 1=k*(b r:ℚ) := by unfold b; push_cast; rw [mid,vy,tt]; ring
  have aa : Q 0=k*(A r:ℚ) := by
    have ad : Q 0=P 0+d := by dsimp [d]; ring
    unfold A; push_cast; rw [ad,ax,tt]; ring
  have ww : Q 2=k*(w r:ℚ) := by unfold w; push_cast; rw [outer,cz,tt]; ring
  have ord : Ordered r := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [tt] at dpos
      exact_mod_cast pos_of_mul_pos_right dpos kp.le
    · have hh := pp.1
      rw [cz] at hh
      exact_mod_cast pos_of_mul_pos_right hh kp.le
    · have hh := pq.2.1
      rw [ww,vy] at hh
      exact_mod_cast lt_of_mul_lt_mul_left hh kp.le
    · have hh := pp.2.2
      rw [by',ax] at hh
      exact_mod_cast lt_of_mul_lt_mul_left hh kp.le
  have primitive : Primitive r := by
    let h := Nat.gcd (Nat.gcd r.a (b r)) (Nat.gcd r.c r.t)
    have da : h∣r.a := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    have db : h∣b r := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    have dc : h∣r.c := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
    have dt : h∣r.t := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
    have dv : h∣r.v := (Nat.dvd_add_left (dvd_mul_of_dvd_right dt 2)).mp db
    apply prime h
    intro i; fin_cases i
    · exact da
    · exact dv
    · exact dc
    · exact dt
  have m : k*(masse r:ℚ)=1 := by
    rw [ax,by',cz] at mp
    change k*((r.a+(b r)+r.c:ℕ):ℚ)=1
    push_cast
    linear_combination mp
  have mNZ : (masse r:ℚ)≠0 := right_ne_zero_of_mul_eq_one m
  have normval {z : ℚ} {n : ℕ} (eq : z=k*n) : z=n/(masse r:ℚ) := by
    apply (eq_div_iff mNZ).mpr
    rw [eq,mul_right_comm,m,one_mul]
  refine ⟨r,ord,primitive,?_,?_⟩
  · funext i; fin_cases i
    · exact normval ax
    · exact normval by'
    · exact normval cz
  · funext i; fin_cases i
    · exact normval aa
    · exact normval vy
    · exact normval ww

theorem exists_primitive_raw {P Q : Zustand} (pp : passiv P) (pq : passiv Q)
    (mp : normiert1 P) (mq : normiert1 Q) (en : energie P=energie Q) (diff : P≠Q) :
    ∃ r : Raw, Ordered r ∧ Primitive r ∧ (dargestellt P Q r ∨ dargestellt Q P r) := by
  have zero : P 0 ≠ Q 0 := by
    intro same
    apply diff
    change P 1+2*P 2=Q 1+2*Q 2 at en
    simp only [normiert1,Fin.sum_univ_three] at mp mq
    funext i
    fin_cases i
    · exact same
    · change P 1=Q 1; linarith only [same,mp,mq,en]
    · change P 2=Q 2; linarith only [same,mp,mq,en]
  rcases lt_or_gt_of_ne zero with a|a
  · obtain ⟨r,h,i,j⟩ := oriented pp pq mp mq en a
    exact ⟨r,h,i,.inl j⟩
  · obtain ⟨r,h,i,j⟩ := oriented pq pp mq mp en.symm a
    exact ⟨r,h,i,.inr j⟩

private theorem masse_pos {r : Raw} (ord : Ordered r) : 0<masse r := by
  have hc := ord.2.1
  dsimp [masse]
  omega

theorem dargestellt_geordnet {P Q : Zustand} {r : Raw} (ord : Ordered r)
    (h : dargestellt P Q r) : P 0<Q 0 := by
  obtain ⟨rfl,rfl⟩ := h
  have mp : (0:ℚ)<masse r := by exact_mod_cast masse_pos ord
  change (r.a:ℚ)/masse r < (A r:ℚ)/masse r
  apply (div_lt_div_iff_of_pos_right mp).mpr
  exact_mod_cast (show r.a<A r by unfold A; exact Nat.lt_add_of_pos_right ord.1)

private theorem gemeinsamen_nenner_teilt {r : Raw} (pr : Primitive r) {M N : ℕ}
    (a : M∣r.a*N) (b' : M∣b r*N) (c : M∣r.c*N) (t : M∣r.t*N) : M∣N := by
  have d := Nat.dvd_gcd (Nat.dvd_gcd a b') (Nat.dvd_gcd c t)
  rw [Nat.gcd_mul_right,Nat.gcd_mul_right,Nat.gcd_mul_right,
    show Nat.gcd (Nat.gcd r.a (b r)) (Nat.gcd r.c r.t)=1 from pr,one_mul] at d
  exact d

theorem primitive_darstellung_eindeutig {P Q : Zustand} {r s : Raw}
    (rord : Ordered r) (sord : Ordered s) (rp : Primitive r) (sp : Primitive s)
    (hr : dargestellt P Q r) (hs : dargestellt P Q s) : r=s := by
  have mr := masse_pos rord
  have ms := masse_pos sord
  have scale {a b : ℕ} (eqn : (a:ℚ)/masse r=(b:ℚ)/masse s) : a*masse s=b*masse r := by
    exact_mod_cast (div_eq_div_iff (Nat.cast_ne_zero.mpr mr.ne') (Nat.cast_ne_zero.mpr ms.ne')).mp eqn
  have l (i : Fin 3) := congrFun (hr.1.symm.trans hs.1) i
  have k (i : Fin 3) := congrFun (hr.2.symm.trans hs.2) i
  have aa : r.a*masse s=s.a*masse r := scale (l 0)
  have bb : b r*masse s=b s*masse r := scale (l 1)
  have cc : r.c*masse s=s.c*masse r := scale (l 2)
  have AA : A r*masse s=A s*masse r := scale (k 0)
  have vv : r.v*masse s=s.v*masse r := scale (k 1)
  have tt : r.t*masse s=s.t*masse r := by
    unfold A at AA
    rw [add_mul,add_mul,aa] at AA
    exact Nat.add_left_cancel AA
  have divis (a b M N : ℕ) (eqn : a*N=b*M) : M ∣ a*N := eqn ▸ dvd_mul_left M b
  have m1 := gemeinsamen_nenner_teilt rp
    (divis _ _ _ _ aa) (divis _ _ _ _ bb) (divis _ _ _ _ cc) (divis _ _ _ _ tt)
  have m2 := gemeinsamen_nenner_teilt sp
    (divis _ _ _ _ aa.symm) (divis _ _ _ _ bb.symm) (divis _ _ _ _ cc.symm) (divis _ _ _ _ tt.symm)
  have total := Nat.dvd_antisymm m1 m2
  rw [total] at aa cc vv tt
  have xa := Nat.eq_of_mul_eq_mul_right ms aa
  have xv := Nat.eq_of_mul_eq_mul_right ms vv
  have xc := Nat.eq_of_mul_eq_mul_right ms cc
  have xt := Nat.eq_of_mul_eq_mul_right ms tt
  cases r
  cases s
  congr

theorem eindeutiger_primitiver_rohsatz {P Q : Zustand} (pp : passiv P) (pq : passiv Q)
    (mp : normiert1 P) (mq : normiert1 Q) (en : energie P=energie Q) (diff : P≠Q) :
    ∃! r : Raw, Ordered r ∧ Primitive r ∧ (dargestellt P Q r ∨ dargestellt Q P r) := by
  obtain ⟨r,ro,rp,rr⟩ := exists_primitive_raw pp pq mp mq en diff
  refine ⟨r,⟨ro,rp,rr⟩,?_⟩
  rintro s ⟨so,sp,sr⟩
  rcases rr with a|a <;> rcases sr with b|b
  · exact primitive_darstellung_eindeutig so ro sp rp b a
  · exact False.elim ((dargestellt_geordnet ro a).not_gt (dargestellt_geordnet so b))
  · exact False.elim ((dargestellt_geordnet ro a).not_gt (dargestellt_geordnet so b))
  · exact primitive_darstellung_eindeutig so ro sp rp b a

theorem gleichentropie_liefert_rohprodukt {P Q : Zustand} {r : Raw} (ord : Ordered r)
    (h : dargestellt P Q r ∨ dargestellt Q P r) (ent : entropie P=entropie Q) : EqualProduct r := by
  apply (entropie_iff_rohgleichheit ord).mp
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ent
  · exact ent.symm

#print axioms exists_primitive_raw
#print axioms eindeutiger_primitiver_rohsatz
#print axioms gleichentropie_liefert_rohprodukt
end Vierklassen.Populationen
