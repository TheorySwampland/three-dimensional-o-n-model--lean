module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Tilt.Record
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Remove the report weight in a finite chart. Integrating out
the unobserved exterior gives a single exterior factor for all words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Tilt

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {L R t u m n : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

open Real (exp)
open Angle (Exterior)

open Shield.Frontier (cell Display)
open Angle.Chart (conditional)
open Recovery.Layer.Band.Tree (combine group)
open Angle (flat tilt)

variable [Nonempty A] {X : Type} [MeasurableSpace X]

structure Field (e : Experiment (Word A m) X) (v : Site) (R u L : ℕ) where
  ν : ProbabilityMeasure Ω
  p : Reference.Letters A
  P : Sensor A 0 L
  κ : ℝ
  δ : ℝ
  free : IsFreeBoundaryState betaChi ν
  reported : Reported ν p P κ δ
  W : Site → Word A m → ℝ
  G : Ω → ℝ
  nonneg : ∀ σ, 0 ≤ G σ
  bounded : IsBoundedObservable G
  outer : ∀ σ τ, (∀ w, index 0 L w ∉ box (combine u m) → σ w = τ w) → G σ = G τ
  spin : X → Ω
  measurable : Measurable spin
  positive : ∀ x, 0 < e.law v R x
  sample : ∀ (x : Word (Word A m) R) (F : Ω → ℝ), IsBoundedObservable F →
    (∫ ω in event e v x, F (spin ω) ∂e.μ.toMeasure) =
      ∫ σ, G σ * exp (tilt W R x) * P.weight (flat x) σ * F σ ∂ν.toMeasure

namespace Field

variable {e : Experiment (Word A m) X} (b : Field e v R u L)

theorem mass (x : Word (Word A m) R) :
    e.law v R x = ∫ σ, b.G σ * exp (tilt b.W R x) * b.P.weight (flat x) σ ∂b.ν.toMeasure := by
  have h := b.sample x (fun _ => 1) ⟨measurable_const,1,fun _ => abs_one.le⟩
  simpa only [setIntegral_const,smul_eq_mul,mul_one,event_mass] using h

theorem law : Law b.ν b.P (combine R m) (e.law v R ∘ group A R m) (tilt b.W R ∘ group A R m) b.G := by
  refine ⟨fun x => b.positive _,b.nonneg,b.bounded,fun x => ?_⟩
  simpa only [flat,Equiv.symm_apply_apply,Function.comp_apply] using b.mass (group A R m x)

theorem identifies (x : Word (Word A m) R) (F : Ω → ℝ) (hf : IsBoundedObservable F) :
    (∫ σ, F σ ∂(conditional e v x).map b.spin) =
      ∫ σ, F σ ∂(b.law.post (flat x)).toMeasure := by
  have he := b.law.joint (flat x) F
  rw [← b.law.post_integral] at he
  simp only [flat,Function.comp_apply,Equiv.apply_symm_apply] at he
  rw [integral_map b.measurable.aemeasurable hf.1.aestronglyMeasurable]
  apply mul_left_cancel₀ (b.positive x).ne'
  rw [event_integral e v x (b.positive x)]
  exact (b.sample x F hf).trans he.symm

theorem posterior (x : Word (Word A m) R) :
    (conditional e v x).map b.spin = (b.law.post (flat x)).toMeasure := by
  have : IsProbabilityMeasure (conditional e v x) := Seed.prob (e.shown v R) id (b.positive x)
  refine Measure.ext fun S hS => (measureReal_eq_measureReal_iff).mp ?_
  rw [← integral_indicator_one hS,← integral_indicator_one hS]
  exact b.identifies x _ ⟨measurable_const.indicator hS,1,fun σ => by
    by_cases h : σ ∈ S <;> simp [h]⟩

end Field
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Tilt
end
