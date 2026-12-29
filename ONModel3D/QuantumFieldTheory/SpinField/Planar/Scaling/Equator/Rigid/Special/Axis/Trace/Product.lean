module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Sample
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Riemann
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Normalization
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! Exact two-point identity for independently pinned samples of two
magnetic tests. Pinning changes spin labels but keeps the cell weights. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Margin (pinPoint)
open Recovery.Strong.Mesh (field)

variable {ν : State} {S : LatticeFamily} {a : Spacing}

private def factorPair (a : Spacing) (f g : RealTest) (b c : Bool)
    (σ : SpinConfiguration 2) (u : Point 2 × Point 2) : ℝ :=
  reading a f (freeze b σ) u.1 * reading a g (freeze c σ) u.2

private theorem measurable_factorPair (a : Spacing) (f g : RealTest) (b c : Bool) :
    Measurable (Function.uncurry (factorPair a f g b c)) := by
  have hf : Measurable (fun u : SpinConfiguration 2 × Point 2 × Point 2 => (freeze b u.1, u.2.1)) :=
    ((continuous_freeze b).measurable.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  have hg : Measurable (fun u : SpinConfiguration 2 × Point 2 × Point 2 => (freeze c u.1, u.2.2)) :=
    ((continuous_freeze c).measurable.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  have h := ((measurable_reading a f).comp hf).mul ((measurable_reading a g).comp hg)
  change Measurable ((fun u : SpinConfiguration 2 × Point 2 × Point 2 => reading a f (freeze b u.1) u.2.1) *
    fun u => reading a g (freeze c u.1) u.2.2)
  simpa only [Function.comp_def, Function.uncurry] using h

private theorem integrable_factorPair (ν : State) (f g : RealTest) (b c : Bool) (ha : a.val ≤ 1) :
    Integrable (Function.uncurry (factorPair a f g b c)) (ν.toMeasure.prod volume) := by
  have hi : Integrable (fun u : Point 2 × Point 2 => |f (rounded a u.1)| * |g (rounded a u.2)|) :=
    (integrable_rounded f ha).abs.mul_prod (integrable_rounded g ha).abs
  refine (hi.comp_snd ν.toMeasure).mono' (measurable_factorPair a f g b c).aestronglyMeasurable ?_
  filter_upwards with u
  change ‖reading a f (freeze b u.1) u.2.1 * reading a g (freeze c u.1) u.2.2‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (reading_le _ _ _ _) (reading_le _ _ _ _) (norm_nonneg _) (abs_nonneg _)

private theorem integral_factorPair (hν : IsFreeBoundaryState betaChi ν)
    (z : UnitFn) (a : Spacing) (f g : RealTest) (b c : Bool) (u : Point 2 × Point 2) :
    2 * (z a).val ^ 2 * (∫ σ, factorPair a f g b c σ u ∂ν.toMeasure) =
      grid ν z a (pinPoint b u.1) (pinPoint c u.2) * f (rounded a u.1) * g (rounded a u.2) := by
  have hi := Mesh.input_of_free hν
  have h := hi.symmetric.coordinate_pair hi.reflected.stationary 0 (cell a (pinPoint c u.2)) (cell a (pinPoint b u.1))
  have he (σ : SpinConfiguration 2) : factorPair a f g b c σ u =
      f (rounded a u.1) * g (rounded a u.2) *
        ((σ (cell a (pinPoint c u.2))).val 0 * (σ (cell a (pinPoint b u.1))).val 0) := by
    simp only [factorPair,reading,freeze,Function.comp_apply,pin_cell]
    ring
  simp only [he, integral_const_mul, h, grid, Threshold.twoPoint_eq]
  norm_num
  ring

theorem sample_pair_grid (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : UnitFn) (f g : RealTest) (b c : Bool) (a : Spacing) (ha : a.val ≤ 1) :
    2 * (∫ σ, sample S z a f b σ * sample S z a g c σ ∂ν.toMeasure) =
      ∫ u : Point 2 × Point 2, grid ν z a (pinPoint b u.1) (pinPoint c u.2) *
        f (rounded a u.1) * g (rounded a u.2) := by
  have he (σ : SpinConfiguration 2) :
      sample S z a f b σ * sample S z a g c σ =
        (z a).val ^ 2 * ∫ u, factorPair a f g b c σ u := by
    rw [sample,sample,field,field,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
      integral_reading hS ha,integral_reading hS ha,mul_mul_mul_comm,← sq]
    exact congrArg _ (integral_prod_mul (reading a f (freeze b σ)) (reading a g (freeze c σ))).symm
  simp only [he, integral_const_mul]
  rw [integral_integral_swap (integrable_factorPair ν f g b c ha),← mul_assoc,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (integral_factorPair hν z a f g b c))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace
end
