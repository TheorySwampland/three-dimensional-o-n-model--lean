module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Weight

/-! A single bounded forecast controls the exterior pairing and every pairing with a function of the terminal report. -/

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

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : FieldLaw 2} {U : ℕ → Sensor (Field 2) A} {p : Letters A}
    {ρ : Measure (Space A)} [IsProbabilityMeasure ρ] {X Z : Field 2 → ℝ}
    {V I O : Finset Site} {n : ℕ} {ε δ : ℝ}
variable {Y : Type} [Fintype Y] {Q : Field 2 → Law Y}
    {M : Report (LettersOn A V) Y} {f g : LettersOn A V → ℝ}

def Weak {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    (Q : Ω → Law Y) (X Z : Ω → ℝ) (δ : ℝ) :=
  ∃ r : Y → ℝ, UnitTest r ∧
    |(∫ ω, Z ω * X ω ∂ν) - ∫ ω, Z ω * (Q ω).mean r ∂ν| ≤ δ ∧
    ∀ h : Y → ℝ, UnitTest h →
      |(∫ ω, X ω * (Q ω).mean h ∂ν) -
        ∫ ω, (Q ω).mean (fun y => r y * h y) ∂ν| ≤ δ

theorem approximates.test (hρ : Coupled μ U ρ) (hd : (U n).draw μ = p)
    (hX : Limited μ.toMeasure X) (hf : UnitTest f) (h : approximates ρ n X f ε)
    (hm : Contracts M)
    (he : ∀ᵐ ω ∂μ.toMeasure, ∀ h, observe (U n) V (M h) ω = (Q ω).mean h)
    {u : Y → ℝ} (hu : UnitTest u) :
    |(∫ ω, X ω * (Q ω).mean u ∂μ.toMeasure) -
      mean p V (fun x => f x * M u x)| ≤ ε := by
  have ht : (∫ ω, X ω * observe (U n) V (M u) ω ∂μ.toMeasure) =
      ∫ ω, X ω * (Q ω).mean u ∂μ.toMeasure :=
    integral_congr_ae (he.mono fun ω hw => congrArg (X ω * ·) (hw u))
  rw [← ht]
  exact approximates.weight hρ hd hX hf (hm u hu) h

theorem exact_test (hd : (U n).draw μ = p)
    (he : ∀ᵐ ω ∂μ.toMeasure, ∀ h, observe (U n) V (M h) ω = (Q ω).mean h)
    (u : Y → ℝ) :
    mean p V (M u) = ∫ ω, (Q ω).mean u ∂μ.toMeasure := by
  rw [← hd,← Meet.Mixing.Private.integral]
  exact integral_congr_ae (he.mono fun _ hw => hw u)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
