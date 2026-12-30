module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab.Grid
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Product
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Riemann

/-! Cell quadrature for two separately pinned magnetic samples in a thermal row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Collision (grid cell rounded rounded_dist measurable_grid measurable_rounded tendsto_rounded)
open Critical.Drop (axial)
open Length.Return (Active)
open Equator.Rigid.Special.Axis.Margin (pinPoint)
open Equator.Rigid.Special.Axis.Reading (event)
open scoped Topology ContDiff

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C : ℝ}
    {a z : ℕ → Spacing} {u : ℕ → Length.Band}

open Collision (UnitFn)
open Recovery.Strong.Mesh (field)
open Equator.Rigid.Special.Axis.Trace (sample factorPair integrable_factorPair)
open Collision (reading integral_reading)
open Equator.Rigid.Special.Axis.Trace (freeze pin_cell)

private theorem integral_factorPair (β : Length.Band)
    (z : UnitFn) (a : Spacing) (f g : RealTest) (b c : Bool) (u : Point 2 × Point 2) :
    2 * (z a).val ^ 2 * (∫ σ, factorPair a f g b c σ u ∂(XY.freeState β).toMeasure) =
      grid (XY.freeState β) z a (pinPoint b u.1) (pinPoint c u.2) * f (rounded a u.1) * g (rounded a u.2) := by
  have hi := Length.input β
  have h := hi.symmetric.coordinate_pair hi.reflected.stationary 0 (cell a (pinPoint c u.2)) (cell a (pinPoint b u.1))
  have he (σ : SpinConfiguration 2) : factorPair a f g b c σ u =
      f (rounded a u.1) * g (rounded a u.2) *
        ((σ (cell a (pinPoint c u.2))).val 0 * (σ (cell a (pinPoint b u.1))).val 0) := by
    simp only [factorPair,reading,freeze,Function.comp_apply,pin_cell]
    ring
  simp only [he, integral_const_mul, h, grid, Threshold.twoPoint_eq]
  norm_num
  ring

theorem sample_pair_grid (β : Length.Band) (hS : IsRawField S)
    (z : UnitFn) (f g : RealTest) (b c : Bool) (a : Spacing) (ha : a.val ≤ 1) :
    2 * (∫ σ, sample S z a f b σ * sample S z a g c σ ∂(XY.freeState β).toMeasure) =
      ∫ u : Point 2 × Point 2, grid (XY.freeState β) z a (pinPoint b u.1) (pinPoint c u.2) *
        f (rounded a u.1) * g (rounded a u.2) := by
  have he (σ : SpinConfiguration 2) :
      sample S z a f b σ * sample S z a g c σ =
        (z a).val ^ 2 * ∫ u, factorPair a f g b c σ u := by
    rw [sample,sample,field,field,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
      integral_reading hS ha,integral_reading hS ha,mul_mul_mul_comm,← sq]
    exact congrArg _ (integral_prod_mul (reading a f (freeze b σ)) (reading a g (freeze c σ))).symm
  simp only [he, integral_const_mul]
  rw [integral_integral_swap (integrable_factorPair (XY.freeState β) f g b c ha),← mul_assoc,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (integral_factorPair β z a f g b c))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab
end
