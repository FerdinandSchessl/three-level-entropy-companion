import PfadKlassen
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

/-! Class patterns of six labelled endpoint forms. -/
namespace FuenfPopulation
open Vierstern Vierstern.Pfad
abbrev E := Fin 6
abbrev V := Fin 5

def ende (i : E) : Endpoint := ⟨⟨i.val / 2, by omega⟩, decide (i.val % 2 = 1)⟩

def echt (r : Raw) (f : E → V) : Prop :=
  ∀ i j, SameClass r (ende i) (ende j) ↔ f i = f j

def fuenfOhneSchleife (r : Raw) : Prop :=
  ∃ f : E → V, echt r f ∧ Function.Surjective f ∧
    ∀ i j, (ende i).axis = (ende j).axis → f i = f j → i = j

def muster : List (E × E) := [(0,4),(0,5),(1,4),(1,5),
                               (0,2),(0,3),(1,2),(1,3),
                               (2,4),(2,5),(3,4),(3,5)]

def partition (p : E × E) (i j : E) : Prop :=
  i = j ∨ (i = p.1 ∧ j = p.2) ∨ (i = p.2 ∧ j = p.1)

private theorem liste : ∀ i j : E,
    (i,j) ∈ muster ↔ i < j ∧ (ende i).axis ≠ (ende j).axis := by decide +kernel

theorem zwoelf_verschiedene : muster.Nodup ∧ muster.length = 12 := by decide +kernel

private theorem einzige_faser {f : E → V} (onto : Function.Surjective f) {i j : E}
    (versch : i ≠ j) (gleich : f i = f j) :
    ∀ u v, f u = f v ↔ partition (i,j) u v := by
  classical
  let ohne := {a : E // a ≠ j}
  let rest : ohne → V := fun a => f a
  have surj : Function.Surjective rest := by
    intro k
    obtain ⟨a,ha⟩ := onto k
    by_cases aj : a = j
    · exact ⟨⟨i,versch⟩, gleich.trans (aj ▸ ha)⟩
    · exact ⟨⟨a,aj⟩,ha⟩
  have zahl : Fintype.card ohne = Fintype.card V := by
    change Fintype.card {a : Fin 6 // a ≠ j} = Fintype.card (Fin 5)
    fin_cases j <;> decide
  have inj := ((Fintype.bijective_iff_surjective_and_card rest).mpr ⟨surj,zahl⟩).1
  have eindeutig {a b : E} (aj : a ≠ j) (bj : b ≠ j) (ab : f a = f b) : a = b :=
    congrArg Subtype.val (inj (a₁ := ⟨a,aj⟩) (a₂ := ⟨b,bj⟩) ab)
  intro u v
  constructor
  · intro eqn
    by_cases uj : u = j
    · subst u
      by_cases vj : v = j
      · exact Or.inl vj.symm
      · exact Or.inr (Or.inr ⟨rfl, eindeutig vj versch (eqn.symm.trans gleich.symm)⟩)
    · by_cases vj : v = j
      · subst v
        exact Or.inr (Or.inl ⟨eindeutig uj versch (eqn.trans gleich.symm), rfl⟩)
      · exact Or.inl (eindeutig uj vj eqn)
  · rintro (rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · exact gleich
    · exact gleich.symm

theorem eindeutiges_muster {r : Raw} (h : fuenfOhneSchleife r) :
    ∃! p, p ∈ muster ∧ ∀ u v, SameClass r (ende u) (ende v) ↔ partition p u v := by
  obtain ⟨f,rel,onto,noloop⟩ := h
  obtain ⟨i,j,ne,eqn⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by decide)
  have orient : ∃ a b : E, a < b ∧ f a = f b := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨i,j,lt,eqn⟩
    · exact ⟨j,i,gt,eqn.symm⟩
  obtain ⟨a,b,lt,ab⟩ := orient
  have good := einzige_faser onto lt.ne ab
  have mem := (liste a b).mpr ⟨lt,fun ax => lt.ne (noloop a b ax ab)⟩
  refine ⟨(a,b),⟨mem,fun u v => (rel u v).trans (good u v)⟩,?_⟩
  rintro ⟨i,j⟩ ⟨incl,hs⟩
  have ij := (liste i j).mp incl
  have hmatch := (hs a b).mp ((rel a b).mpr ab)
  rcases hmatch with bad | ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact False.elim (lt.ne bad)
  · exact Prod.ext ha.symm hb.symm
  · change a = j at ha
    change b = i at hb
    subst j i
    exact False.elim (lt_asymm lt ij.1)

#print axioms eindeutiges_muster
end FuenfPopulation
