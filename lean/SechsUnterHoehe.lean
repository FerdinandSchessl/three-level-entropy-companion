import SechsTraeger
import SchrittNetz
import WieferichDreieck
import DreifachAnker

/-! Excluding three hits below the applicable height bound. -/
namespace SechsNetz
open Vierstern Vierstern.Pfad

theorem sechs_unter_hoehe {r : Raw} {p q : ℕ} (o : Ordered r) (pr : Primitive r)
    (ent : EqualProduct r) (rk : RankTwo r p q) (six : Sechs r) (bound : A r<2^131) : False := by
  have noloop (i : Axis) : ¬ SameClass r ⟨i,false⟩ ⟨i,true⟩ := by
    intro cls
    have eq := congrArg Endpoint.high (six _ _ cls)
    contradiction
  have onlyTwo (l:ℕ) (lp:l.Prime) (act:Aktiv r l) : l=2 := by
    by_contra ne
    have odd : 2<l := lt_of_le_of_ne lp.two_le (Ne.symm ne)
    by_cases divides : l∣r.t
    · obtain ⟨z0,z1,z2⟩ := SchrittNetz.schrittzeile_null o pr ent rk noloop lp divides
      simp [Aktiv,z0,z1,z2] at act
    · obtain ⟨s,⟨hx,hy,hz⟩,nx,ny,nz⟩ := traegerdreieck o ent six lp odd divides act
      obtain ⟨J,u,d,ju,uu,du,out,mid⟩ :=
        Sechs.Dreieck.gegenpotenz s lp o ent hx hy hz divides nx ny nz
      have geo := Sechs.Dreieck.gegenanker_modquadrat s lp o ent hx hy hz nx ny nz
      have fits : Lx r s ≤ A r ∧ Ly r s ≤ A r ∧ Lz r s ≤ A r := by
        have h := range_counts o
        rcases s with ⟨sx,sy,sz⟩
        cases sx <;> cases sy <;> cases sz <;> simp [Lx,Ly,Lz,leaf] <;> omega
      exact Sechsklassen.Wieferich.ende_aus_hoehe lp odd bound fits.1 fits.2.1 fits.2.2 ju uu du out mid geo
  have ap : Aktiv r p := by
    by_contra! h
    simp only [Aktiv,not_or,not_not] at h
    have z := rk.nonzero
    simp [tx,ty,tz,h] at z
  have aq : Aktiv r q := by
    by_contra! h
    simp only [Aktiv,not_or,not_not] at h
    have z := rk.nonzero
    simp [tx,ty,tz,h] at z
  have same := (onlyTwo p rk.prime_p ap).trans (onlyTwo q rk.prime_q aq).symm
  subst q
  have h := rk.nonzero
  simp [tx,ty,tz,mul_comm] at h

#print axioms sechs_unter_hoehe
end SechsNetz
