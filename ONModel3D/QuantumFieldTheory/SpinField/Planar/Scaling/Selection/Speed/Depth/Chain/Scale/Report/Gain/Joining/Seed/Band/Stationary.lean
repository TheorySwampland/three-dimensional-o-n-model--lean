module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Tilt.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Local.Mean

/-! The weighted joint sample is invariant under any Gibbs update
inside the box of fine reports, even when only selected cells are updated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band.Tree (combine group)
open Angle (flat Exterior)
open Angle.Chart (conditional)
open Reflect.Trial (posterior_stays)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t u m n : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

def Stationary (P : Sensor A 0 L) (μ : Measure (Word A R × Ω)) : Prop :=
  ∀ T ⊆ box R, ∀ {F : Word A R × Ω → ℝ} {B : ℝ}, Stress.Fixed.Gap.Report.Test F B →
    (∫ q, ∫ τ, F (q.1,τ) ∂(resample P q.1 T q.2).toMeasure ∂μ) = ∫ q, F q ∂μ

omit [Nonempty A] in
theorem Angle.Exterior.resampled (e : Exterior ν P R u) (hν : IsFreeBoundaryState betaChi ν)
    (hT : T ⊆ box u) (y : Word A R) {F : Ω → ℝ} {B : ℝ}
    (hF : Stress.Fixed.Gap.Report.Test F B) :
    (∫ σ, ∫ τ, F τ ∂(resample P y T σ).toMeasure ∂(e.post y).toMeasure) =
      ∫ σ, F σ ∂(e.post y).toMeasure := by
  obtain ⟨hm,C,hC⟩ := e.bound y
  have hd : Stress.Fixed.Gap.Report.Test (e.density y) C := ⟨hm,hC⟩
  rw [e.law,e.law,← posterior_stays hν P T y (hd.mul hF)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [resample_fixed (P := P) (y := y) (V := T) (σ := σ)] with τ ht
  exact congrArg (· * F τ) (e.outside y σ τ fun w hw => (ht w fun h => hw (hT h)).symm)

namespace Tilt.Field

variable {X : Type} [MeasurableSpace X] {e : Experiment (Word A m) X}

theorem average_joint (b : Field e v R u L) {F : Word A (combine R m) × Ω → ℝ} {B : ℝ}
    (hf : Stress.Fixed.Gap.Report.Test F B) :
    (∫ y, F y ∂b.joint.toMeasure) =
      ∑ x, e.law v R x * ∫ σ, F (flat x,σ) ∂(b.law.post (flat x)).toMeasure := by
  have h := Tilt.average e b.measurable b.positive hf
  simp_rw [b.posterior] at h
  exact h

theorem stationary (b : Field e v R R L) : Stationary b.P b.joint.toMeasure := by
  intro T hT F B hf
  have h (y) : Stress.Fixed.Gap.Report.Test (fun σ => F (y,σ)) B := hf.comp measurable_prodMk_left
  have hg : Stress.Fixed.Gap.Report.Test (fun q : Word A (combine R m) × Ω =>
      ∫ τ, F (q.1,τ) ∂(resample b.P q.1 T q.2).toMeasure) B :=
    ⟨measurable_from_prod_countable_right fun y => (resample_test (h y)).1,fun q => (h q.1).mean _⟩
  rw [b.average_joint hg,b.average_joint hf]
  exact Finset.sum_congr rfl fun x _ => congrArg (e.law v R x * ·)
    ((b.law.exterior b.outer).resampled b.free hT (flat x) (h (flat x)))

end Tilt.Field
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed
end
