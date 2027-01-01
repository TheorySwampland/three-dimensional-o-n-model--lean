module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Weak
import Mathlib.Tactic.Linarith

/-! Compare the true field and the restored finite pattern. The same predictor must serve the constant and nonconstant terminal tests. -/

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

open Chain.Scale.Report.Gain.Trace (Strict)

theorem compare (hρ : Coupled μ U ρ) (hd : (U n).draw μ = p)
    (hX : Limited μ.toMeasure X) (hZ : Limited μ.toMeasure Z)
    (hε : 0 ≤ ε) (hF : Local I f) (hf : UnitTest f) (hx : approximates ρ n X f ε)
    (hG : Local O g) (hg : UnitTest g) (hz : approximates ρ n Z g ε)
    (hm : Contracts M)
    (he : ∀ᵐ ω ∂μ.toMeasure, ∀ h, observe (U n) V (M h) ω = (Q ω).mean h)
    (hp : Strict p) (hs : Forecast (table p hp V) M I O δ) :
    Weak μ.toMeasure Q X Z (δ + 3*ε) := by
  obtain ⟨r,hr,h⟩ := hs f hF hf
  refine ⟨r,hr,?_,fun u hu => ?_⟩
  · have hw := approximates.mul hρ hZ hX hg hf hz hx
    have h₁ := approximates.test hρ hd (hZ.mul hX) (hg.mul hf) hw hm he
      (u := fun _ => 1) (fun _ => abs_one.le)
    have h₂ := h g hG hg (fun _ => 1) (fun _ => abs_one.le)
    have h₃ := approximates.test hρ hd hZ hg hz hm he hr
    simp only [Law.mean_const,mul_one,mul_assoc] at h₁
    simp only [mul_one] at h₂
    rw [abs_sub_comm] at h₃
    have ht := (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)
    exact ((abs_sub_le _ _ _).trans (add_le_add ht h₃)).trans_eq (by ring)
  have h₁ := approximates.test hρ hd hX hf hx hm he hu
  have h₂ := h (fun _ => 1) (fun _ _ _ => rfl) (fun _ => abs_one.le) u hu
  simp only [one_mul] at h₂
  rw [← exact_test hd he]
  exact ((abs_sub_le _ _ _).trans (add_le_add h₁ h₂)).trans (by linarith only [hε])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
