module

public import ONModel3D.StatisticalMechanics.Cylinder.Selected.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Concentration.Mirror
import Mathlib.Tactic

/-! Reflection axes for three independently chosen even periods. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Selected

open Filter MeasureTheory
open High (Torus)
open PhaseDiagram
open QuantumFieldTheory.SpinField.Critical
open scoped Topology InnerProductSpace

variable {N L a b d : ℕ+} {β ρ m δ h ε : ℝ}

open FixedCenter.Moderate.Domination (Mirror)
open FixedCenter.Large.Spectrum (step)
open Concentration (Axis ends)

theorem step_zero (a b d : ℕ+) : step (High.box a b d) 0 = (1,0,0) := by
  simp [step, High.box]

theorem step_one (a b d : ℕ+) : step (High.box a b d) 1 = (0,1,0) := by
  simp [step, High.box]

theorem step_two (a b d : ℕ+) : step (High.box a b d) 2 = (0,0,1) := by
  simp [step, High.box]

def timeAxis (a b d : ℕ+) : Axis (step (High.box a b d)) 0 a.val where
  coord := AddMonoidHom.fst _ _
  lift := AddMonoidHom.inl _ _
  right _ := rfl
  unit := (step_zero _ _ _).symm
  other j hj := by
    obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
    · rw [step_one]; rfl
    · rw [step_two]; rfl

def firstAxis (a b d : ℕ+) : Axis (step (High.box a b d)) 1 b.val where
  coord := (AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)
  lift := (AddMonoidHom.inr _ _).comp (AddMonoidHom.inl _ _)
  right _ := rfl
  unit := (step_one _ _ _).symm
  other j hj := by
    obtain rfl | rfl : j = 0 ∨ j = 2 := by omega
    · rw [step_zero]; rfl
    · rw [step_two]; rfl

def secondAxis (a b d : ℕ+) : Axis (step (High.box a b d)) 2 d.val where
  coord := (AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)
  lift := (AddMonoidHom.inr _ _).comp (AddMonoidHom.inr _ _)
  right _ := rfl
  unit := (step_two _ _ _).symm
  other j hj := by
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rw [step_zero]; rfl
    · rw [step_one]; rfl

abbrev site (a b d : ℕ+) := ends (step (High.box a b d))

theorem exists_mirror (ha : Even a.val) (hb : Even b.val) (hd : Even d.val) (e : Torus a b d × Fin 3) :
    ∃ M : Mirror (site a b d),
      ¬ (M.lower (site a b d (e,false)) ↔ M.lower (site a b d (e,true))) := by
  obtain ⟨x, i⟩ := e
  fin_cases i
  · exact (timeAxis a b d).exists_mirror ha x
  · exact (firstAxis a b d).exists_mirror hb x
  · exact (secondAxis a b d).exists_mirror hd x

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Selected
end
