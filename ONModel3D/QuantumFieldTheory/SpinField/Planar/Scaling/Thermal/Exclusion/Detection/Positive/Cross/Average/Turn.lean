module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Remote

/-! Quarter turns of a lattice configuration are read by an exact
change of the magnetic labels, with the annulus unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function Critical Uniqueness
open QFTInfra.Foundation
open scoped Classical Topology
open Mixing (turn turn_first turn_second)
open Wall.Separation

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {t : ℝ}

def twist (g : Annulus t) : Annulus t :=
  ⟨(Annulus.component (0,Annulus.project g 1)).val -
    (Annulus.component (1,Annulus.project g 0)).val, by
    intro x hx
    by_contra he
    apply hx
    have hz (a : Annulus t) : a.val x = 0 := Classical.byContradiction fun ha => he (a.property x ha)
    rw [sub_apply,hz,hz,sub_zero]⟩

theorem turn_test (h : Realizes ν S p u Q) (hS : IsRawField S)
    (n : ℕ) (σ : SpinConfiguration 2) (g : Annulus t) :
    Window.normalized h n σ (twist g).val = Window.normalized h n (turn σ) g.val := by
  change Window.normalized h n σ (componentTest (N := 2) 0 (Annulus.project g 1).val -
    componentTest 1 (Annulus.project g 0).val) = _
  rw [map_sub,← Restriction.column_eq h t n hS 0 σ (Annulus.project g 1),
    ← Restriction.column_eq h t n hS 1 σ (Annulus.project g 0),
    ← Restriction.vector_eq h t n hS (turn σ) g,Restriction.vector,Critical.assemble_apply]
  erw [Fin.sum_univ_two]
  change _ = Restriction.column h t n 0 (turn σ) (Annulus.project g 0).val +
    Restriction.column h t n 1 (turn σ) (Annulus.project g 1).val
  simp only [Annulus.project,Restriction.column_apply,turn_first,turn_second,mul_neg,
    Finset.sum_neg_distrib]
  ring

def turn_score (F : Decision (Annulus t)) : Decision (Annulus t) :=
  ⟨F.count,twist ∘ F.label,F.score,F.range⟩

theorem lattice_turn (h : Realizes ν S p u Q) (hS : IsRawField S)
    (F : Decision (Annulus t)) (n : ℕ) (σ : SpinConfiguration 2) :
    (turn_score F).lattice h n σ = F.lattice h n (turn σ) := by
  refine congrArg F.score (funext fun i => ?_)
  exact turn_test h hS n σ (F.label i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average
end
