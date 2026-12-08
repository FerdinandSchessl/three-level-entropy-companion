import Mindesthoehe
import SechsTraeger
import SchrittNetz

/-! Lower height bound for a hypothetical six-class collision. -/
namespace Sechs.Wieferich
open Vierstern Vierstern.Pfad SechsNetz

theorem untergrenze_sechs {r : Raw} {p q : ℕ} (o : Ordered r) (pr : Primitive r)
    (ent : EqualProduct r) (rk : RankTwo r p q) (six : SechsNetz.Sechs r) :
    4^1093 < A r := by
  have noloop (i : Axis) : ¬ SameClass r ⟨i,false⟩ ⟨i,true⟩ := by
    intro same
    have := congrArg Endpoint.high (six _ _ same)
    contradiction
  have pa : Aktiv r p := by
    by_contra! h
    simp only [Aktiv,not_or,not_not] at h
    have n := rk.nonzero
    simp [tx,ty,tz,h] at n
  have qa : Aktiv r q := by
    by_contra! h
    simp only [Aktiv,not_or,not_not] at h
    have n := rk.nonzero
    simp [tx,ty,tz,h] at n
  have ne : p≠q := by
    rintro rfl
    have n := rk.nonzero
    simp [tx,ty,tz,mul_comm] at n
  have hit : ∃ l, l.Prime ∧ 2<l ∧ Aktiv r l := by
    have p2 := rk.prime_p.two_le
    have q2 := rk.prime_q.two_le
    by_cases small : p=2
    · exact ⟨q,rk.prime_q,by omega,qa⟩
    · exact ⟨p,rk.prime_p,by omega,pa⟩
  obtain ⟨l,pl,odd,act⟩ := hit
  have nt : ¬l∣r.t := by
    intro step
    obtain ⟨x,y,z⟩ := SchrittNetz.schrittzeile_null_ohne_rang o pr ent noloop pl step
    simp [Aktiv,x,y,z] at act
  obtain ⟨s,⟨hx,hy,hz⟩,nx,ny,nz⟩ := traegerdreieck o ent six pl odd nt act
  exact am_rohpaar s pl odd o ent hx hy hz nt nx ny nz

#print axioms untergrenze_sechs
end Sechs.Wieferich
