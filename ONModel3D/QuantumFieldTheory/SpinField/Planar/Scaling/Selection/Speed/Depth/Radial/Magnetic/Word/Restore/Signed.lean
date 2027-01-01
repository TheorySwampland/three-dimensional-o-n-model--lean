module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Injection

/-! Signed tests need bounds only almost everywhere on the field. Their products and exact pullbacks retain these bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Finset Filter Reference MeasureTheory
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Trace (Local fill fill_apply)
open Joining.Division (Space Coupled letters measurable_letters Covers Close Moments)
open Recovery.Strong.Magnetic (info info_le)
open QFTInfra.Foundation (Point)
open Meet.Mixing.Private (observe array)
open Meet.Mixing (mean)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
local notation "LettersOn" => Chain.Scale.Report.Gain.Trace.Pattern
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {V : Finset Site}

structure Limited {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (X : Ω → ℝ) : Prop where
  meas : Measurable X
  bound : ∀ᵐ ω ∂ν, |X ω| ≤ 1

namespace Limited

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ν : Measure Ω} {η : Measure Ξ} {f g : Ω → ℝ}

theorem mul (hf : Limited ν f) (hg : Limited ν g) : Limited ν (fun x => f x * g x) := by
  refine ⟨hf.meas.mul hg.meas,?_⟩
  filter_upwards [hf.bound,hg.bound] with x hx hy
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hx

theorem comp (hf : Limited ν f) {u : Ξ → Ω} (hu : MeasurePreserving u η ν) :
    Limited η (f ∘ u) :=
  ⟨hf.meas.comp hu.measurable,hu.quasiMeasurePreserving.ae hf.bound⟩

theorem integrable [IsFiniteMeasure ν] (hf : Limited ν f) : Integrable f ν :=
  .of_bound hf.meas.aestronglyMeasurable 1 (by simpa only [Real.norm_eq_abs] using hf.bound)

end Limited

theorem pattern_limited {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {f : LettersOn A V → ℝ} (hf : UnitTest f) {u : Ω → Site → A} (hu : Measurable u)
    : Limited ν (fun x => f (V.restrict (u x))) :=
  ⟨(measurable_of_finite f).comp ((Finset.measurable_restrict _).comp hu),.of_forall fun _ => hf _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
