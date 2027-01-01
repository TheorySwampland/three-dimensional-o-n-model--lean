module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure.Integral
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Smooth calculus in the ambient space of bounded functions on
configurations. Integration is used only on the closed space of
measurable functions, where its extension agrees pointwise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open Equator.Quiet.Profile (amp codim gain)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open scoped Topology ContDiff BoundedContinuousFunction

namespace Response

open Selection.Network
open Selection.Letter.Period.Magnetic
open Selection.Network.Table (Label)

abbrev Spin := SpinConfiguration 2
abbrev Ambient := Label Spin →ᵇ ℝ

theorem average (F : Frame) :
    ∃ E : Ambient →L[ℝ] ℝ, ∀ f : Ambient,
      Measurable (fun σ : Spin => f (Label.of σ)) →
      E f = ∫ σ : Spin, f (Label.of σ) ∂F.ν.toMeasure := by
  let I := N.integralForm (integrable_const (μ := F.ν.toMeasure) (1:ℝ))
  obtain ⟨E,hE,_⟩ := exists_extension_norm_eq (Table.borel Spin) I
  refine ⟨E,fun f hf => (hE ⟨f,hf⟩).trans ?_⟩
  change ∫ σ : Spin, (1:ℝ) * f (Label.of σ) ∂F.ν.toMeasure = _
  simp

def evaluation (σ : Spin) : Ambient →+* ℝ where
  toFun f := f (Label.of σ)
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

theorem ambient_exp (f : Ambient) (σ : Spin) :
    NormedSpace.exp f (Label.of σ) = Real.exp (f (Label.of σ)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.map_exp (evaluation σ)
    (BoundedContinuousFunction.evalCLM ℝ (β := ℝ) (Label.of σ)).continuous f

theorem smooth_exp : ContDiff ℝ ∞ (NormedSpace.exp : Ambient → Ambient) :=
  contDiff_iff_contDiffAt.mpr fun f => (NormedSpace.exp_analytic (𝕂 := ℝ) f).contDiffAt

end Response

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
