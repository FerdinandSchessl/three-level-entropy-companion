import PfadKlassen
import SchrittteilerX
import SchrittWurzeln
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! Endpoint valuations at primes dividing the common step. -/
namespace SchrittNetz
open Vierstern Vierstern.Pfad

private theorem val_row {r : Raw} {x y z h : ℚ} (m : InPlane r x y z h) (p : ℕ) :
    x*(dx r p:ℚ) + y*(dy r p:ℚ) + z*(dz r p:ℚ) +
       h*((vp p (A r):ℚ)-2*(vp p (b r):ℚ)+(vp p (w r):ℚ))=0 := by
  simp only [dx,dy,dz,Int.cast_sub]
  linear_combination m p

private theorem not_single {r : Raw} (o : Ordered r) (ent : EqualProduct r)
    (noloop : ∀ i : Axis, ¬SameClass r ⟨i,false⟩ ⟨i,true⟩) (l : ℕ) :
    (dy r l=0 → dz r l=0 → dx r l=0) ∧
    (dx r l=0 → dz r l=0 → dy r l=0) ∧
    (dx r l=0 → dy r l=0 → dz r l=0) := by
  obtain ⟨ha,hv,hc,hA,hb,hw,_⟩ := range_counts o
  have raw:=val_row (raw_in_plane o ent) l
  have sx : ∀ x y z h, InPlane r x y z h → dy r l=0 → dz r l=0 → dx r l≠0 →
      x*(r.t:ℚ)=r.a*h := by
    intro x y z h m dy dz dzx
    have line:=val_row m l
    have cr:=raw
    simp only [dy,dz,Int.cast_zero,mul_zero,add_zero] at line cr
    apply mul_right_cancel₀ (show (dx r l:ℚ)≠0 by exact_mod_cast dzx)
    linear_combination (r.t:ℚ)*line - h*cr
  have sy : ∀ x y z h, InPlane r x y z h → dx r l=0 → dz r l=0 → dy r l≠0 →
      y*(r.t:ℚ)=r.v*h := by
    intro x y z h m dx dz dzy
    have line:=val_row m l
    have cr:=raw
    simp only [dx,dz,Int.cast_zero,mul_zero,zero_add,add_zero] at line cr
    apply mul_right_cancel₀ (show (dy r l:ℚ)≠0 by exact_mod_cast dzy)
    linear_combination (r.t:ℚ)*line - h*cr
  have sz : ∀ x y z h, InPlane r x y z h → dx r l=0 → dy r l=0 → dz r l≠0 →
      z*(r.t:ℚ)=r.c*h := by
    intro x y z h m dx dy dzz
    have line:=val_row m l
    have cr:=raw
    simp only [dx,dy,Int.cast_zero,mul_zero,zero_add,add_zero] at line cr
    apply mul_right_cancel₀ (show (dz r l:ℚ)≠0 by exact_mod_cast dzz)
    linear_combination (r.t:ℚ)*line - h*cr
  refine ⟨?_,?_,?_⟩
  · intro y z
    by_contra x
    apply noloop 0
    refine ⟨(r.a:ℚ)/(A r),by positivity,?_⟩
    intro i j k h m
    have key:=sx _ _ _ _ m y z x
    simp [eval,μ]
    field_simp [show (A r:ℚ)≠0 by exact_mod_cast hA.ne']
    unfold A
    push_cast
    linarith only [key]
  · intro x z
    by_contra y
    apply noloop 1
    refine ⟨(r.v:ℚ)/(b r),by positivity,?_⟩
    intro i j k h m
    have key:=sy _ _ _ _ m x z y
    simp [eval,μ]
    field_simp [show (b r:ℚ)≠0 by exact_mod_cast hb.ne']
    unfold b
    push_cast
    linarith only [key]
  · intro x y
    by_contra z
    apply noloop 2
    refine ⟨(r.c:ℚ)/(w r),by positivity,?_⟩
    intro i j k h m
    have key:=sz _ _ _ _ m x y z
    simp [eval,μ]
    field_simp [show (w r:ℚ)≠0 by exact_mod_cast hw.ne']
    unfold w
    push_cast
    linarith only [key]

private theorem whole_step_factor {p n m k : ℕ} (hp : p.Prime) (hn : 0<n)
    (divm : p^k ∣ m) (changeVal : vp p n ≠ vp p (n+m)) : p^k ∣ n := by
  letI : Fact p.Prime := ⟨hp⟩
  have hn' : 0<n+m := by omega
  by_contra bad
  let d := padicValNat p n
  have lt : d<k := Nat.lt_of_not_ge (fun h => bad ((padicValNat_dvd_iff_le hn.ne').mpr h))
  have small : p^d ∣ n+m := dvd_add pow_padicValNat_dvd ((pow_dvd_pow p lt.le).trans divm)
  have large : ¬p^(d+1) ∣ n+m := by
    intro hi
    have dm := (pow_dvd_pow p lt).trans divm
    exact pow_succ_padicValNat_not_dvd hn.ne' ((Nat.dvd_add_left dm).mp hi)
  have lo : d≤padicValNat p (n+m) := (padicValNat_dvd_iff_le hn'.ne').mp small
  have top : ¬d+1≤padicValNat p (n+m) := fun h => large ((padicValNat_dvd_iff_le hn'.ne').mpr h)
  apply changeVal
  simp only [vp,Nat.factorization_def _ hp]
  exact_mod_cast (show d=padicValNat p (n+m) by omega)

private theorem impossible_gap {p t lo hi m : ℕ} (hp : p.Prime) (ht : 0<t)
    (pt : p∣t) (unit : ¬p∣lo) (hm : m=1 ∨ m=2) (forward : hi=lo+m*t)
    (powers : ∃ J B D : ℕ, 0<J ∧ 0<D ∧ D<B ∧
        lo=J*D^(p^padicValNat p t) ∧ hi=J*B^(p^padicValNat p t)) : False := by
  letI : Fact p.Prime := ⟨hp⟩
  let k := padicValNat p t
  let s := p^k
  obtain ⟨J,B,D,jp,dp,db,low,high⟩ := powers
  change lo=J*D^s at low
  change hi=J*B^s at high
  have sp : 0<s := pow_pos hp.pos _
  have kp : 0<k := one_le_padicValNat_of_dvd ht.ne' pt
  have mp : 0<m := by rcases hm with h|h <;> omega
  have jn : ¬p∣J := fun h => unit (low ▸ dvd_mul_of_dvd_left h _)
  have dn : ¬p∣D := fun h => unit (low ▸ dvd_mul_of_dvd_right (dvd_pow h sp.ne') _)
  have gap : J*(B^s-D^s)=m*t := by
    rw [Nat.mul_sub, ← high, ← low, forward, Nat.add_sub_cancel_left]
  have zJ : (J:ZMod p) ≠ 0 := fun h => jn ((ZMod.natCast_eq_zero_iff ..).mp h)
  have zt : (t:ZMod p)=0 := (ZMod.natCast_eq_zero_iff ..).mpr pt
  have castgap : (J:ZMod p)*B^s = J*D^s + (m:ZMod p)*t := by
    rw [high,low] at forward
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow] using congrArg (fun n : ℕ => (n:ZMod p)) forward
  have bd : (B:ZMod p)=(D:ZMod p) := by
    rw [zt,mul_zero,add_zero] at castgap
    change (J:ZMod p)*(B:ZMod p)^(p^k) = J*(D:ZMod p)^(p^k) at castgap
    simpa only [ZMod.pow_card_pow] using mul_left_cancel₀ zJ castgap
  have pbd : p ∣ B-D := (Nat.modEq_iff_dvd' db.le).mp
    ((ZMod.natCast_eq_natCast_iff ..).mp bd.symm)
  have bn : ¬p∣B := by
    intro vb
    have bz := (ZMod.natCast_eq_zero_iff ..).mpr vb
    exact dn ((ZMod.natCast_eq_zero_iff ..).mp (bd.symm.trans bz))
  have delta : B^s-D^s ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_left db sp.ne')
  have raw := congrArg (padicValNat p) gap
  rw [padicValNat.mul jp.ne' delta,padicValNat.mul mp.ne' ht.ne',
      padicValNat.eq_zero_of_not_dvd jn,zero_add] at raw
  have hav : 1≤padicValNat p (B-D) := one_le_padicValNat_of_dvd (Nat.sub_ne_zero_of_lt db) pbd
  have pows : padicValNat p s = k := padicValNat.prime_pow _
  by_cases two : p=2
  · subst p
    have sev : Even s := even_iff_two_dvd.mpr (dvd_pow_self _ kp.ne')
    have sumdiv : 2∣B+D := by omega
    have sump : 0<B+D := by omega
    have suv : 1≤padicValNat 2 (B+D) := one_le_padicValNat_of_dvd sump.ne' sumdiv
    have choice : 4∣B+D ∨ 4∣B-D := by omega
    have strong : 2≤padicValNat 2 (B+D) ∨ 2≤padicValNat 2 (B-D) := by
      rcases choice with h|h
      · exact Or.inl ((padicValNat_dvd_iff_le sump.ne').mp h)
      · exact Or.inr ((padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt db)).mp h)
    have lte:=padicValNat.pow_two_sub_pow db pbd bn sp.ne' sev
    have mm : padicValNat 2 m ≤ 1 := by rcases hm with rfl|rfl <;> simp
    change padicValNat 2 (B^s-D^s)=padicValNat 2 m+k at raw
    omega
  · have op : Odd p := hp.odd_of_ne_two two
    have nom : ¬ p∣m := by
      intro h
      have l := Nat.le_of_dvd mp h
      have := hp.two_le
      rcases hm with hm|hm <;> omega
    have lte:=padicValNat.pow_sub_pow op db pbd bn sp.ne'
    change padicValNat p (B^s-D^s)=padicValNat p m+k at raw
    rw [padicValNat.eq_zero_of_not_dvd nom] at raw
    omega

private theorem middle_divisor {r : Raw} (o : Ordered r) (ent : EqualProduct r)
    {s : ℕ} (a : s∣r.a) (c : s∣r.c) (t : s∣r.t) (cop : s.Coprime r.v) (l : ℕ) :
    (s:ℤ) ∣ vp l (b r) - vp l r.v := by
  have cop' : Int.gcd (s:ℤ) (r.v:ℤ)=1 := by exact cop
  apply Int.dvd_of_dvd_mul_right_of_gcd_one (b := (r.v:ℤ)) _ cop'
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := c
  obtain ⟨k,hk⟩ := t
  refine ⟨-(i:ℤ)*vp l r.a - 2*k*vp l (b r) - j*vp l r.c +
             (i+k:ℤ)*vp l (A r) + (j+k:ℤ)*vp l (w r),?_⟩
  have row := product_row o ent l
  have hA : (A r:ℤ) = s*((i:ℤ)+k) := by unfold A; rw [hi,hk]; push_cast; ring
  have hB : (b r:ℤ) = r.v+2*s*(k:ℤ) := by unfold b; rw [hk]; push_cast; ring
  have hW : (w r:ℤ) = s*((j:ℤ)+k) := by unfold w; rw [hj,hk]; push_cast; ring
  have ai : (r.a:ℤ)=s*(i:ℤ) := by exact_mod_cast hi
  have cj : (r.c:ℤ)=s*(j:ℤ) := by exact_mod_cast hj
  rw [hA,hB,hW,ai,cj] at row
  linear_combination row

private theorem unit_values {p n m : ℕ} (unit : ¬p∣n) (step : p∣m) :
    vp p n=0 ∧ vp p (n+m)=0 := by
  have u2 : ¬p∣n+m := fun h => unit ((Nat.dvd_add_left step).mp h)
  simp [vp,Nat.factorization_eq_zero_of_not_dvd unit,Nat.factorization_eq_zero_of_not_dvd u2]

theorem schrittzeile_null_ohne_rang {r : Raw} {l : ℕ} (o : Ordered r) (pr : Primitive r)
    (ent : EqualProduct r) (noloop : ∀ i : Axis, ¬ SameClass r ⟨i,false⟩ ⟨i,true⟩)
    (hl : l.Prime) (lt : l∣r.t) : dx r l=0 ∧ dy r l=0 ∧ dz r l=0 := by
  letI : Fact l.Prime := ⟨hl⟩
  let k := padicValNat l r.t
  let s := l^k
  have st : s∣r.t := pow_padicValNat_dvd
  have st2 : s∣2*r.t := dvd_mul_of_dvd_right st _
  have lt2 : l∣2*r.t := dvd_mul_of_dvd_right lt _
  have ⟨ha,hv,hc,_,_,_,_⟩ := range_counts o
  have ⟨singleX,singleY,singleZ⟩ := not_single o ent noloop l
  have free : ¬l∣r.a ∨ ¬l∣r.v ∨ ¬l∣r.c := by
    by_contra! h
    have bdiv := dvd_add h.2.1 lt2
    have all := Nat.dvd_gcd (Nat.dvd_gcd h.1 bdiv) (Nat.dvd_gcd h.2.2 lt)
    exact hl.not_dvd_one (pr ▸ all)
  rcases free with unit|unit|unit
  · have ⟨v0,v1⟩ := unit_values unit lt
    have x0 : dx r l=0 := by simp [dx,A,v0,v1]
    by_contra failed
    have yn : dy r l≠0 := fun yz => failed ⟨x0,yz,singleZ x0 yz⟩
    have zn : dz r l≠0 := fun zz => failed ⟨x0,singleY x0 zz,zz⟩
    have vy : s∣r.v := whole_step_factor hl hv st2 (fun vv => yn (sub_eq_zero.mpr vv))
    have cz : s∣r.c := whole_step_factor hl hc st (fun vv => zn (sub_eq_zero.mpr vv.symm))
    have ypow := FuenfPopulation.gemeinsame_potenz ha
      (show r.a<A r by unfold A; have := o.1; omega) (IsoliertesX.schrittteiler o pr ent vy cz st)
    exact impossible_gap hl o.1 lt unit (Or.inl rfl) (by simp [A]) ypow
  · have ⟨v0,v1⟩ := unit_values unit lt2
    have y0 : dy r l=0 := by simp [dy,b,v0,v1]
    by_contra failed
    have xn : dx r l≠0 := fun xx => failed ⟨xx,y0,singleZ xx y0⟩
    have zn : dz r l≠0 := fun zz => failed ⟨singleX y0 zz,y0,zz⟩
    have ax : s∣r.a := whole_step_factor hl ha st (fun vv => xn (sub_eq_zero.mpr vv.symm))
    have cz : s∣r.c := whole_step_factor hl hc st (fun vv => zn (sub_eq_zero.mpr vv.symm))
    have cop : s.Coprime r.v := (hl.coprime_iff_not_dvd.mpr unit).pow_left k
    have ypow := FuenfPopulation.gemeinsame_potenz hv
      (show r.v<b r by unfold b; have := o.1; omega) (middle_divisor o ent ax cz st cop)
    exact impossible_gap hl o.1 lt unit (Or.inr rfl) (by rfl) ypow
  · have ⟨v0,v1⟩ := unit_values unit lt
    have z0 : dz r l=0 := by simp [dz,w,v0,v1]
    by_contra failed
    have xn : dx r l≠0 := fun xx => failed ⟨xx,singleY xx z0,z0⟩
    have yn : dy r l≠0 := fun yy => failed ⟨singleX yy z0,yy,z0⟩
    have ax : s∣r.a := whole_step_factor hl ha st (fun vv => xn (sub_eq_zero.mpr vv.symm))
    have vy : s∣r.v := whole_step_factor hl hv st2 (fun vv => yn (sub_eq_zero.mpr vv))
    have ypow := FuenfPopulation.gemeinsame_potenz hc
      (show r.c<w r by unfold w; have := o.1; omega) (FuenfPopulation.schrittteiler o pr ent ax vy st)
    exact impossible_gap hl o.1 lt unit (Or.inl rfl) (by simp [w]) ypow

theorem schrittzeile_null {r : Raw} {p q l : ℕ} (ord : Ordered r) (prim : Primitive r)
    (ent : EqualProduct r) (_rank : RankTwo r p q)
    (noloop : ∀ i : Axis, ¬SameClass r ⟨i,false⟩ ⟨i,true⟩) (hl : l.Prime) (lt : l∣r.t) :
    dx r l=0 ∧ dy r l=0 ∧ dz r l=0 :=
  schrittzeile_null_ohne_rang ord prim ent noloop hl lt

#print axioms schrittzeile_null_ohne_rang
#print axioms schrittzeile_null
end SchrittNetz
