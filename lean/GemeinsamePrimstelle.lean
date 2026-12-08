import FuenfAnker
import Mathlib.RingTheory.Coprime.Lemmas

/-! Prime support shared by selected raw endpoints. -/
namespace GemeinsamePrimstelle

open Vierstern Vierstern.Pfad FuenfAnker Matrix

private def Dreieck (a b c : ℤ) : Prop :=
  min a b ≤ c ∧ min a c ≤ b ∧ min b c ≤ a

private theorem groesser {m n l r : ℤ} (hn : 0 < n) (hm : n < m) (hr : 0 ≤ r)
    (hl : r < l) : ¬(m*l=n*r ∨ m*l= -(n*r)) := by
  have hmul : n*r < m*l := calc
    n*r ≤ m*r := mul_le_mul_of_nonneg_right hm.le hr
    _ < m*l := Int.mul_lt_mul_of_pos_left hl (lt_trans hn hm)
  have hnon := mul_nonneg hn.le hr
  omega

private theorem profil {m n h j a b f e : ℤ}
    (hn : 0 < n) (hm : n < m) (cop : IsCoprime m n)
    (hh : 0 < h) (ha : 0 ≤ a) (hb : 0 ≤ b) (hbn : b < n)
    (hf : 0 < f) (he : 0 ≤ e) (he1 : e ≤ 1)
    (trennung : a = 0 ∨ b = 0)
    (xx : Dreieck (h+a) (2*f) j) (yy : Dreieck (h+b) f (j+e))
    (balance : m*(2*f-h-a)=n*(f-h-b) ∨ m*(2*f-h-a)= -(n*(f-h-b))) :
    a=h ∧ b=0 ∧ 2*h≤j := by
  unfold Dreieck at xx yy
  obtain ⟨x1,x2,x3⟩ := xx
  obtain ⟨y1,y2,y3⟩ := yy
  have bz : b=0 := by
    by_contra bne
    have bp : 0 < b := by omega
    have az : a=0 := trennung.resolve_right bne
    have fklein : f < h+b := by
      by_contra! ge
      exact groesser hn hm (by omega : 0≤f-h-b) (by omega : f-h-b<2*f-h-a) balance
    have jend : j+e=f := by omega
    have jz : j=h := by omega
    have db : m ∣ n*(b-e) := by
      rcases balance with plus | minus
      · have non := mul_nonpos_of_nonneg_of_nonpos hn.le (show f-h-b ≤ 0 by omega)
        have pos := mul_pos (lt_trans hn hm) (show 0 < 2*f-h-a by omega)
        omega
      · refine ⟨h+2*e,?_⟩
        linear_combination -minus - (2*m+n)*jend + (2*m+n)*jz - m*az
    have dv : m ∣ b-e := cop.dvd_of_dvd_mul_left db
    by_cases eq : b=e
    · have pos := mul_pos (lt_trans hn hm) (show 0 < 2*f-h-a by omega)
      have zr : f-h-b=0 := by omega
      simp [zr] at balance
      omega
    · have pos : 0 < b-e := by omega
      have le := Int.le_of_dvd pos dv
      omega
  have flo : h ≤ f := by
    by_contra! bad
    omega
  have fhi : f ≤ h := by
    by_contra! bad
    have az : a=0 := by omega
    exact groesser hn hm (by omega : 0≤f-h-b) (by omega : f-h-b<2*f-h-a) balance
  have fh : f=h := by omega
  have line : m*(h-a)=0 := by
    simpa [bz,fh,show 2*h-h=h by ring] using balance
  have az : a=h := by
    have hzero := (mul_eq_zero.mp line).resolve_left (lt_trans hn hm).ne'
    omega
  omega

private theorem triangle_add {p x y : ℕ} (hp : p.Prime) (hx : x ≠ 0) (hy : y ≠ 0) :
    Dreieck (vp p x) (vp p (x+y)) (vp p y) := by
  have hxy : x+y ≠ 0 := by omega
  have h₁ : min (x.factorization p) ((x+y).factorization p) ≤ y.factorization p := by
    apply (hp.pow_dvd_iff_le_factorization hy).mp
    have a := (hp.pow_dvd_iff_le_factorization hx).mpr (min_le_left (x.factorization p)
      ((x+y).factorization p))
    have b := (hp.pow_dvd_iff_le_factorization hxy).mpr (min_le_right (x.factorization p)
      ((x+y).factorization p))
    exact (Nat.dvd_add_right a).mp b
  have h₂ : min (x.factorization p) (y.factorization p) ≤ (x+y).factorization p := by
    apply (hp.pow_dvd_iff_le_factorization hxy).mp
    exact dvd_add ((hp.pow_dvd_iff_le_factorization hx).mpr (min_le_left _ _))
      ((hp.pow_dvd_iff_le_factorization hy).mpr (min_le_right _ _))
  have h₃ : min ((x+y).factorization p) (y.factorization p) ≤ x.factorization p := by
    apply (hp.pow_dvd_iff_le_factorization hx).mp
    have a := (hp.pow_dvd_iff_le_factorization hxy).mpr (min_le_left ((x+y).factorization p)
      (y.factorization p))
    have b := (hp.pow_dvd_iff_le_factorization hy).mpr (min_le_right ((x+y).factorization p)
      (y.factorization p))
    exact (Nat.dvd_add_left b).mp a
  unfold Dreieck vp
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂,by exact_mod_cast h₃⟩

private theorem triangle_choice {p x t : ℕ} (hp : p.Prime) (hx : x ≠ 0) (ht : t ≠ 0)
    (s : Bool) : Dreieck (vp p (center s x (x+t))) (vp p (leaf s x (x+t))) (vp p t) := by
  have h := triangle_add hp hx ht
  cases s
  · exact h
  · change Dreieck (vp p (x+t)) (vp p x) (vp p t)
    exact ⟨by simpa only [min_comm (vp p (x+t)) (vp p x)] using h.1,h.2.2,h.2.1⟩

private theorem prime_rows {r : Raw} {p q l : ℕ}
    (ord : Ordered r) (eq : EqualProduct r) (rank : RankTwo r p q)
    (s : Axis → Bool) (join : SameClass r ⟨0,s 0⟩ ⟨1,s 1⟩)
    (cu : ¬l ∣ r.c) (wu : ¬l ∣ w r) :
    vp l (opposite r s 0) = 2*vp l (opposite r s 1) ∧
    (selected r s 0:ℤ)*dx r l + (selected r s 1:ℤ)*dy r l=0 := by
  obtain ⟨Y,_,_,hh⟩ := component_anchor ord eq rank (Equiv.refl _) s join
  have hz := hh l
  change (r.t:ℚ)*(leafRow r s l:ℚ) = _ * (dz r l:ℚ) at hz
  have hdz : dz r l=0 := by simp [dz,vp_zero wu,vp_zero cu]
  rw [hdz,Int.cast_zero,mul_zero] at hz
  have ht : (r.t:ℚ) ≠ 0 := by exact_mod_cast ord.1.ne'
  have lf : leafRow r s l=0 := by exact_mod_cast (mul_eq_zero.mp hz).resolve_left ht
  have vop : vp l (opposite r s 2) = 0 := by
    cases tag : s 2 <;> simp [opposite,rawValue,tag,vp_zero cu,vp_zero wu]
  have le := lf
  unfold leafRow at le
  have rr := raw_anchor ord eq s l
  rw [Fin.sum_univ_three] at rr
  change (r.t:ℤ) * leafRow r s l + ((selected r s 0:ℤ)*dx r l +
    (selected r s 1:ℤ)*dy r l + (selected r s 2:ℤ)*dz r l)=0 at rr
  exact ⟨by omega, by simpa only [lf,hdz,mul_zero,zero_add,add_zero] using rr⟩

private theorem valuation_mul {p a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    vp p (a*b) = vp p a + vp p b := by
  simp [vp,Nat.factorization_mul ha hb,Finsupp.add_apply]

private theorem sign_balance {r : Raw} {l g m n : ℕ} (s : Axis → Bool)
    (gg : g ≠ 0) (hx : selected r s 0 = g*m) (hy : selected r s 1 = g*n)
    (raw : (selected r s 0:ℤ)*dx r l + (selected r s 1:ℤ)*dy r l=0) :
    (m:ℤ)*(vp l (opposite r s 0)-vp l (selected r s 0)) =
        (n:ℤ)*(vp l (opposite r s 1)-vp l (selected r s 1)) ∨
    (m:ℤ)*(vp l (opposite r s 0)-vp l (selected r s 0)) =
        -((n:ℤ)*(vp l (opposite r s 1)-vp l (selected r s 1))) := by
  have gz : (g:ℤ) ≠ 0 := by exact_mod_cast gg
  rw [hx, hy, Nat.cast_mul, Nat.cast_mul] at raw
  have rel : (m:ℤ)*dx r l + (n:ℤ)*dy r l=0 := by
    apply (mul_eq_zero.mp (show (g:ℤ)*((m:ℤ)*dx r l + (n:ℤ)*dy r l)=0 by
      linear_combination raw)).resolve_left gz
  cases ix : s 0 <;> cases iy : s 1 <;>
    simp [selected,opposite,rawValue,ix,iy,dx,dy] at rel ⊢
  · left; linear_combination rel
  · right; linear_combination rel
  · right; linear_combination -rel
  · left; linear_combination -rel

theorem profil_aus_rohdaten {r : Raw} {p q l g m n : ℕ}
    (ord : Ordered r) (prim : Primitive r) (eq : EqualProduct r) (rank : RankTwo r p q)
    (s : Axis → Bool) (join : SameClass r ⟨0,s 0⟩ ⟨1,s 1⟩)
    (xc : selected r s 0=g*m) (yc : selected r s 1=g*n)
    (mn : n<m) (cop : m.Coprime n) (lp : l.Prime) (lg : l ∣ g) (lt' : l ∣ r.t) :
    vp l m = vp l g ∧ vp l n=0 ∧ 2*vp l g ≤ vp l r.t ∧
    vp l (selected r s 0)=2*vp l g ∧ vp l (opposite r s 0)=2*vp l g ∧
    vp l (selected r s 1)=vp l g ∧ vp l (opposite r s 1)=vp l g ∧
    vp l r.c=0 ∧ vp l (w r)=0 := by
  obtain ⟨ha,hv,_,_,_,_,_⟩ := range_counts ord
  have ypos : 0 < g*n := yc ▸ raw_pos ord ⟨1,s 1⟩
  have gn : g ≠ 0 := left_ne_zero_of_mul ypos.ne'
  have nz : n ≠ 0 := right_ne_zero_of_mul ypos.ne'
  have mz : m ≠ 0 := by omega
  have both_x : l ∣ r.a ∧ l ∣ A r := by
    have H : l ∣ selected r s 0 := xc ▸ dvd_mul_of_dvd_left lg m
    cases h : s 0 <;> simp [selected,rawValue,h,A] at H ⊢
    · exact ⟨H,dvd_add H lt'⟩
    · exact ⟨(Nat.dvd_add_left lt').mp H,H⟩
  have both_y : l ∣ r.v ∧ l ∣ b r := by
    have H : l ∣ selected r s 1 := yc ▸ dvd_mul_of_dvd_left lg n
    have d2 : l ∣ 2*r.t := dvd_mul_of_dvd_right lt' 2
    cases h : s 1 <;> simp [selected,rawValue,h,b] at H ⊢
    · exact ⟨H,dvd_add H d2⟩
    · exact ⟨(Nat.dvd_add_left d2).mp H,H⟩
  have cu : ¬l ∣ r.c := by
    intro lc
    have d := Nat.dvd_gcd (Nat.dvd_gcd both_x.1 both_y.2) (Nat.dvd_gcd lc lt')
    rw [show Nat.gcd (Nat.gcd r.a (b r)) (Nat.gcd r.c r.t)=1 from prim] at d
    exact lp.not_dvd_one d
  have wu : ¬l ∣ w r := fun h => cu ((Nat.dvd_add_left lt').mp h)
  have ⟨fx,br⟩ := prime_rows ord eq rank s join cu wu
  have bal := sign_balance s gn xc yc br
  have vx : vp l (selected r s 0)=vp l g + vp l m := xc ▸ valuation_mul gn mz
  have vy : vp l (selected r s 1)=vp l g + vp l n := yc ▸ valuation_mul gn nz
  rw [fx,vx,vy] at bal
  simp only [sub_add_eq_sub_sub] at bal
  have xx : Dreieck (vp l (selected r s 0)) (vp l (opposite r s 0)) (vp l r.t) := by
    simpa [select_eq,opposite_eq,rawValue,A] using triangle_choice lp ha.ne' ord.1.ne' (s 0)
  have yy : Dreieck (vp l (selected r s 1)) (vp l (opposite r s 1)) (vp l (2*r.t)) := by
    simpa [select_eq,opposite_eq,rawValue,b] using
      triangle_choice lp hv.ne' (show 2*r.t≠0 by positivity [ord.1]) (s 1)
  rw [vx,fx] at xx
  rw [vy,valuation_mul (by decide) ord.1.ne',add_comm (vp l 2)] at yy
  have csep : vp l m=0 ∨ vp l n=0 := by
    by_cases ld : l ∣ m
    · right
      apply vp_zero
      intro ldn
      have one : l∣1 := cop.gcd_eq_one ▸ Nat.dvd_gcd ld ldn
      exact lp.not_dvd_one one
    · exact Or.inl (vp_zero ld)
  have fy : 0 < vp l (opposite r s 1) := by
    apply vp_pos lp (raw_pos ord ⟨1,!(s 1)⟩).ne'
    cases h : s 1 <;> simp [rawValue,both_y]
  have nn (k : ℕ) : 0 ≤ vp l k := by unfold vp; positivity
  have bnd : vp l n < (n:ℤ) := by unfold vp; exact_mod_cast Nat.factorization_lt l nz
  have ebnd : vp l 2 ≤ 1 := by
    have k := Nat.factorization_lt l (by decide : (2:ℕ)≠0)
    unfold vp
    omega
  have ppf := profil (m:=(m:ℤ)) (n:=(n:ℤ)) (by exact_mod_cast Nat.pos_of_ne_zero nz)
    (by exact_mod_cast mn) cop.isCoprime (vp_pos lp gn lg) (nn m) (nn n)
    bnd fy (nn 2) ebnd csep xx yy bal
  obtain ⟨pa,pb,pk⟩ := ppf
  refine ⟨pa,pb,pk,by omega,?_,by omega,?_,vp_zero cu,vp_zero wu⟩
  all_goals
    unfold Dreieck at xx yy
    obtain ⟨x1,x2,x3⟩ := xx
    obtain ⟨y1,y2,y3⟩ := yy
    have hg := vp_pos lp gn lg
    have epos := nn 2
    omega

theorem schrittquadrat {r : Raw} {p q g m n : ℕ}
    (ord : Ordered r) (prim : Primitive r) (eq : EqualProduct r) (rank : RankTwo r p q)
    (s : Axis → Bool) (join : SameClass r ⟨0,s 0⟩ ⟨1,s 1⟩)
    (xc : selected r s 0=g*m) (yc : selected r s 1=g*n)
    (mn : n<m) (cop : m.Coprime n) :
    let u := Nat.gcd g r.t
    u ∣ m ∧ u.Coprime (m/u) ∧ u^2 ∣ r.t := by
  let u := Nat.gcd g r.t
  have ypos : 0 < g*n := yc ▸ raw_pos ord ⟨1,s 1⟩
  have gn := left_ne_zero_of_mul ypos.ne'
  have mz : m ≠ 0 := by omega
  have un : u ≠ 0 := Nat.gcd_ne_zero_right ord.1.ne'
  have vals (l : ℕ) (lp : l.Prime) (lu : l ∣ u) :
      u.factorization l = m.factorization l ∧ 2*u.factorization l ≤ r.t.factorization l := by
    have lg := dvd_trans lu (Nat.gcd_dvd_left g r.t)
    have lt' := dvd_trans lu (Nat.gcd_dvd_right g r.t)
    have hprof := profil_aus_rohdaten ord prim eq rank s join xc yc mn cop lp lg lt'
    unfold vp at hprof
    have hl : m.factorization l=g.factorization l := by exact_mod_cast hprof.1
    have hj : 2*g.factorization l≤r.t.factorization l := by exact_mod_cast hprof.2.2.1
    have gu : u.factorization l = min (g.factorization l) (r.t.factorization l) := by
      change (Nat.gcd g r.t).factorization l = _
      rw [Nat.factorization_gcd gn ord.1.ne']
      rfl
    omega
  have um : u ∣ m := by
    apply (Nat.factorization_prime_le_iff_dvd un mz).mp
    intro l lp
    by_cases lu : l ∣ u
    · exact (vals l lp lu).1.le
    · simp [Nat.factorization_eq_zero_of_not_dvd lu]
  have uq : u^2 ∣ r.t := by
    apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero 2 un) ord.1.ne').mp
    intro l lp
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    by_cases lu : l ∣ u
    · exact (vals l lp lu).2
    · simp [Nat.factorization_eq_zero_of_not_dvd lu]
  have unit : u.Coprime (m/u) := by
    apply Nat.coprime_of_dvd
    intro l lp lu lquot
    have split : m/u*u=m := Nat.div_mul_cancel um
    have v := (vals l lp lu).1
    have qn : m/u≠0 := by
      intro z
      rw [z,zero_mul] at split
      exact mz split.symm
    have factors := congrArg (fun k : ℕ => k.factorization l) split
    change (m/u*u).factorization l=m.factorization l at factors
    rw [Nat.factorization_mul qn un,Finsupp.add_apply] at factors
    have e := lp.factorization_pos_of_dvd qn lquot
    omega
  exact ⟨um,unit,uq⟩

theorem unitärer_schrittteiler {r : Raw} {p q : ℕ}
    (ord : Ordered r) (prim : Primitive r) (eq : EqualProduct r) (rank : RankTwo r p q)
    (s : Axis → Bool) (join : SameClass r ⟨0,s 0⟩ ⟨1,s 1⟩) :
    let x := selected r s 0
    let y := selected r s 1
    let g := Nat.gcd x y
    let u := Nat.gcd g r.t
    u ∣ x/g ∧ u.Coprime (x/g/u) ∧ u^2 ∣ r.t := by
  let x := selected r s 0
  let y := selected r s 1
  let g := Nat.gcd x y
  have xpos : 0 < x := raw_pos ord ⟨0,s 0⟩
  have xy : y<x := by
    have large := ord.2.2.2
    unfold b at large
    cases e : s 0 <;> cases h : s 1 <;>
      simp [x,y,selected,rawValue,e,h,A,b] <;> omega
  have ex : x=g*(x/g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)).symm
  have ey : y=g*(y/g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)).symm
  have smaller : y/g < x/g := by
    apply Nat.lt_of_mul_lt_mul_left (a:=g)
    simpa only [← ex,← ey] using xy
  have reduced : (x/g).Coprime (y/g) := Nat.gcd_div_gcd_div_gcd_of_pos_left xpos
  exact schrittquadrat ord prim eq rank s join ex ey smaller reduced

#print axioms profil_aus_rohdaten
#print axioms unitärer_schrittteiler
end GemeinsamePrimstelle
