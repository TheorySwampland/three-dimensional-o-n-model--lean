module

public import ONModel3D.StatisticalMechanics.Cylinder.Concentration.Axis
public import ONModel3D.StatisticalMechanics.Cylinder.Periodic.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination.Mirror
import Mathlib.Tactic

/-! Bond-plane reflections for all even prisms, including periods of length two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Concentration

open MeasureTheory Finset
open scoped InnerProductSpace

open FixedCenter.Moderate.Domination (Mirror)
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step step_zero step_one step_two)
open Cylinder.Periodic (T)

variable {V : Type} [AddCommGroup V] {v : Fin 3 → V} {i : Fin 3} {p : ℕ}

def ends (v : Fin 3 → V) (d : (V × Fin 3) × Bool) :=
  if d.2 then d.1.1 + v d.1.2 else d.1.1

namespace Axis

variable (A : Axis v i p) (a : ZMod p)

def edge (e : V × Fin 3) : V × Fin 3 :=
  (if e.2 = i then A.reflect a (e.1 + v e.2) else A.reflect a e.1, e.2)

theorem edge_edge (e : V × Fin 3) : A.edge a (A.edge a e) = e := by
  obtain ⟨x, j⟩ := e
  by_cases h : j = i
  · subst j
    simp only [edge, ite_true, reflect_main, involutive]
  · simp only [edge, h, ite_false, involutive]

variable [NeZero p]

def mirror (hp : Even p) : Mirror (ends v) where
  lower := A.lower a
  flip := ⟨A.reflect a, A.reflect a, A.involutive a, A.involutive a⟩
  edge := ⟨A.edge a, A.edge a, A.edge_edge a, A.edge_edge a⟩
  turn e := decide (e.2 = i)
  flip_flip := A.involutive a
  edge_edge := A.edge_edge a
  turn_edge _ := rfl
  site_edge := by
    rintro ⟨x, j⟩ b
    change ends v (A.edge a (x, j), _) = A.reflect a (ends v ((x, j), b))
    by_cases h : j = i
    · subst j
      cases b <;> simp [edge, ends, reflect_main]
    · cases b <;> simp [edge, ends, h, reflect_side _ _ _ h]
  lower_flip x := by
    change A.lower a (A.reflect a x) ↔ ¬ A.lower a x
    simp only [lower, reflected, mirror_lower hp]
  cross := by
    rintro ⟨x, j⟩ h
    obtain ⟨rfl, hj⟩ := A.cross a hp x j h
    refine ⟨?_, decide_eq_true rfl⟩
    change A.edge a (x, _) = (x, _)
    simp only [edge, ite_true, hj]

include A in
theorem exists_mirror (hp : Even p) (x : V) : ∃ M : Mirror (ends v),
    ¬ (M.lower (ends v ((x,i), false)) ↔ M.lower (ends v ((x,i), true))) := by
  have h : A.coord x - (A.coord x + 1) = -1 - (0 : ZMod p) := by abel
  refine ⟨A.mirror (A.coord x + 1) hp, ?_⟩
  change ¬ (A.lower (A.coord x + 1) x ↔ A.lower (A.coord x + 1) (x + v i))
  rw [lower, lower, map_add, coord_unit, sub_self, h, mirror_lower hp]
  tauto

end Axis

variable {n : ℕ} {L : ℕ+}

def timeAxis (n : ℕ) (L : ℕ+) : Axis (step (prismMap n L.val)) 0 n where
  coord := AddMonoidHom.fst _ _
  lift := AddMonoidHom.inl _ _
  right _ := rfl
  unit := (step_zero _ _).symm
  other j hj := by
    obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
    · rw [step_one]; rfl
    · rw [step_two]; rfl

def firstAxis (n : ℕ) (L : ℕ+) : Axis (step (prismMap n L.val)) 1 L.val where
  coord := (AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)
  lift := (AddMonoidHom.inr _ _).comp (AddMonoidHom.inl _ _)
  right _ := rfl
  unit := (step_one _ _).symm
  other j hj := by
    obtain rfl | rfl : j = 0 ∨ j = 2 := by omega
    · rw [step_zero]; rfl
    · rw [step_two]; rfl

def secondAxis (n : ℕ) (L : ℕ+) : Axis (step (prismMap n L.val)) 2 L.val where
  coord := (AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)
  lift := (AddMonoidHom.inr _ _).comp (AddMonoidHom.inr _ _)
  right _ := rfl
  unit := (step_two _ _).symm
  other j hj := by
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rw [step_zero]; rfl
    · rw [step_one]; rfl

abbrev site (n : ℕ) (L : ℕ+) := ends (step (prismMap n L.val))

theorem exists_mirror [NeZero n] (hn : Even n) (hL : Even L.val) (e : T n L × Fin 3) :
    ∃ M : Mirror (site n L),
      ¬ (M.lower (site n L (e,false)) ↔ M.lower (site n L (e,true))) := by
  obtain ⟨x, i⟩ := e
  fin_cases i
  · exact (timeAxis n L).exists_mirror hn x
  · exact (firstAxis n L).exists_mirror hL x
  · exact (secondAxis n L).exists_mirror hL x


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Concentration
end
