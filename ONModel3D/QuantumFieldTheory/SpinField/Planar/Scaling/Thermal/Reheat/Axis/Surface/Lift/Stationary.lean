module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Move.Field
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Stationary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! Translation invariance on a heated realization. Rounding the
displacement uses the current mesh and preserves its row law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics (shift)
open StatisticalMechanics.PhaseDiagram
open Selection.Letter.Packet.Field.Annulus
open scoped Topology

variable {S : LatticeFamily} {Q : FieldLaw 2}

private theorem shift_law (β : Length.Band) (hS : IsRawField S)
    (z : Spacing → Spacing) (a : Spacing) (x : Point 2) :
    (law (XY.freeState β) S z a).map (move (Collision.rounded a x)) = law (XY.freeState β) S z a := by
  let b := Collision.cell a x
  let Y := fun σ => (z a).val • S a σ
  have ht := ((lattice_scaled hS z) a).2
  have he : move (Collision.rounded a x) ∘ Y = Y ∘ shift b := by
    funext σ
    apply ContinuousLinearMap.ext
    intro g
    have hh := (Equiv.addLeft b).hasSum_iff.mpr
      (ht σ (g.compSubConstCLM ℝ (Collision.rounded a x)))
    refine (hh.congr_fun ?_).unique (ht (shift b σ) g)
    intro y
    have hy : (fun i => a.val * ((b+y) i : ℝ)) - Collision.rounded a x =
        (fun i => a.val * (y i : ℝ)) := by
      funext i
      change a.val * ((b+y) i : ℝ) - a.val * (b i : ℝ) = _
      simp [mul_add]
    simp only [Function.comp_apply,Equiv.coe_addLeft,SchwartzMap.compSubConstCLM_apply,hy]
    rfl
  have hs := Surface.Plane.shift_preserves β b
  have hm : Measurable Y := ((lattice_scaled hS z) a).1
  change ((XY.freeState β).map Y).map (move (Collision.rounded a x)) = (XY.freeState β).map Y
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (measurable_move _) hm,he,← Measure.map_map hm hs.measurable,hs.map_eq]

theorem stationary (hS : IsRawField S) (hQ : Q ∈ family S) (x : Point 2) :
    MeasurePreserving (Selection.Letter.Packet.Field.Annulus.move x) Q.toMeasure Q.toMeasure := by
  obtain ⟨b,a,z,h⟩ := hQ
  have := OrderedPhase.fieldLaw_t2Space 2
  have hx := (Collision.tendsto_rounded x).comp (NonGaussian.Ratio.tendsto_atBot_of_vanishing h.fine)
  have hm : Q.map (move x) = Q :=
    tendsto_nhds_unique_of_eventuallyEq (Recovery.Plane.moving_law h.field.1 hx) h.field.1
      (.of_forall fun i => shift_law (b i) hS (fun _ => z i) (a i) x)
  exact ⟨measurable_move x,congrArg ProbabilityMeasure.toMeasure hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface
end
