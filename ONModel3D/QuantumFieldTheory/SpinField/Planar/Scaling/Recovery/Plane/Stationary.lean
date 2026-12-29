module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Move.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Translate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Joint.Motion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Joint.Integral
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! # Stationarity at arbitrary physical displacements

Round the displacement at the current mesh. The resulting translation
acts exactly as a reindexing of the lattice spins. Joint continuity on
the strong dual lets the rounded displacement vary in the weak limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane

open Critical Scaling Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics (shift)
open Selection.Letter.Packet.Field.Annulus
open Thermal.Heated.Exterior.Joint (continuous_transport moving)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {μ : FieldLaw 2}

private theorem shift_law (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (a : Spacing) (x : Point 2) :
    (law ν S z a).map (move (Collision.rounded a x)) = law ν S z a := by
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
    simp only [Function.comp_apply,Equiv.coe_addLeft,SchwartzMap.compSubConstCLM_apply,hy,shift]
  have hs := Thermal.Bond.shift_preserves hν b
  have hm : Measurable Y := ((lattice_scaled hS z) a).1
  change (ν.map Y).map (move (Collision.rounded a x)) = ν.map Y
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (measurable_move _) hm,he,← Measure.map_map hm hs.measurable,hs.map_eq]

private theorem moving_law {ρ : ℕ → FieldLaw 2} {t : ℕ → Point 2} {x : Point 2}
    (hl : Tendsto ρ atTop (𝓝 μ)) (ht : Tendsto t atTop (𝓝 x)) :
    Tendsto (fun i => (ρ i).map (move (t i))) atTop (𝓝 (μ.map (move x))) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  have hc : Continuous (fun r : Field 2 × Point 2 => F (move r.2 r.1)) :=
    F.continuous.comp (continuous_transport.comp continuous_swap)
  simp only [ProbabilityMeasure.toMeasure_map,integral_map
    (measurable_move _).aemeasurable F.continuous.aestronglyMeasurable]
  exact moving hl ht (F := fun u ω => F (move u ω)) hc (fun _ _ => F.norm_coe_le_norm _)

theorem stationary (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    {a : ℕ → Spacing} {z : Spacing → Spacing} (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ)) (x : Point 2) :
    MeasurePreserving (Selection.Letter.Packet.Field.Annulus.move x) μ.toMeasure μ.toMeasure := by
  have := OrderedPhase.fieldLaw_t2Space 2
  have hx := (Collision.tendsto_rounded x).comp (Ratio.tendsto_atBot_of_vanishing ha)
  have hm : μ.map (move x) = μ := tendsto_nhds_unique_of_eventuallyEq (moving_law hl hx) hl
    (Eventually.of_forall fun i => shift_law hν hS z (a i) x)
  exact ⟨measurable_move x,congrArg ProbabilityMeasure.toMeasure hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane
end
