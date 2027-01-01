module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Approximate
import Mathlib.Tactic.Ring

/-! The same coupled draw compares two signed tests and their product, paying the sum of their individual approximation errors. -/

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

variable {f g : LettersOn A V → ℝ}

private theorem pair_error {x y u v : ℝ} (hy : |y| ≤ 1) (hu : |u| ≤ 1) :
    |x*y-u*v| ≤ |x-u| + |y-v| := by
  rw [show x*y-u*v = (x-u)*y + u*(y-v) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hy)
    (mul_le_of_le_one_left (abs_nonneg _) hu)

theorem approximates.mul (hρ : Coupled μ U ρ) (hX : Limited μ.toMeasure X)
    (hZ : Limited μ.toMeasure Z) (hf : UnitTest f) (hg : UnitTest g)
    (h : approximates ρ n X f ε) (h' : approximates ρ n Z g δ) :
    approximates ρ n (fun ω => X ω * Z ω) (fun x => f x * g x) (ε+δ) := by
  have hx := hX.comp hρ.field
  have hz := hZ.comp hρ.field
  have hv := pattern_limited ρ hf (measurable_letters n)
  have hw := pattern_limited ρ hg (measurable_letters n)
  have ha := (hx.integrable.sub hv.integrable).abs
  have hb := (hz.integrable.sub hw.integrable).abs
  have hc := ((hx.mul hz).integrable.sub (hv.mul hw).integrable).abs
  refine le_trans ?_ (add_le_add h h')
  refine le_trans ?_ (integral_add ha hb).le
  exact integral_mono_ae hc (ha.add hb) ((hz.bound.and hv.bound).mono fun _ hω =>
    pair_error hω.1 hω.2)

omit [IsProbabilityMeasure ρ] in
theorem letter_mean (hρ : Coupled μ U ρ) (hd : (U n).draw μ = p)
    (f : LettersOn A V → ℝ) :
    (∫ ω, f (V.restrict (letters n ω)) ∂ρ) = mean p V f := by
  have hm : Measurable (fun x : Site → A => f (V.restrict x)) :=
    (measurable_of_finite f).comp (Finset.measurable_restrict _)
  exact (Joining.Division.pull (hρ.word hd) hm.aestronglyMeasurable).trans (Meet.Bulk.cylinder p f)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
