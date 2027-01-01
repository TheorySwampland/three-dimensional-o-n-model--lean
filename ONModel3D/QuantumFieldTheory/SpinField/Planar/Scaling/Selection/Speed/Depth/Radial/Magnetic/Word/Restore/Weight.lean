module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Pair

/-! Test the fine prediction against a bounded field variable using the coupled sample. No independence of field variables is required. -/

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

open Carrier.Spin (joint hidden)

variable {f g : LettersOn A V → ℝ}

omit [IsProbabilityMeasure ρ] in
theorem letter_weight (hρ : Coupled μ U ρ) (hX : Limited μ.toMeasure X)
    (hg : UnitTest g) (n : ℕ) :
    (∫ p, X p.1 * g (V.restrict (letters n p)) ∂ρ) =
      ∫ ω, X ω * observe (U n) V g ω ∂μ.toMeasure := by
  have hx := hX.comp (hidden (U n) μ)
  have hw := pattern_limited (joint (U n) μ) hg measurable_snd
  have hi := (hx.mul hw).integrable
  refine (Joining.Division.pull (hρ.pair n) hi.aestronglyMeasurable).trans
    ((Measure.integral_compProd hi).trans (integral_congr_ae (.of_forall fun ω => ?_)))
  dsimp only
  rw [Survey.finite_observe]
  exact integral_const_mul (μ := (U n).given ω) (X ω) (fun y => g (V.restrict y))

theorem approximates.weight (hρ : Coupled μ U ρ) (hd : (U n).draw μ = p)
    (hX : Limited μ.toMeasure X) (hf : UnitTest f) (hg : UnitTest g)
    (h : approximates ρ n X f ε) :
    |(∫ ω, X ω * observe (U n) V g ω ∂μ.toMeasure) -
      mean p V (fun x => f x * g x)| ≤ ε := by
  have hx := hX.comp hρ.field
  have hv := pattern_limited ρ hf (measurable_letters n)
  have hw := pattern_limited ρ hg (measurable_letters n)
  rw [← letter_weight hρ hX hg,← letter_mean hρ hd]
  have hi := (hx.mul hw).integrable
  have hj := (hv.mul hw).integrable
  refine (Joining.Division.integral_distance hi hj).trans ?_
  refine (integral_mono_ae (hi.sub hj).abs (hx.integrable.sub hv.integrable).abs ?_).trans h
  filter_upwards [hw.bound] with ω hω
  simp only [Pi.sub_apply,← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
