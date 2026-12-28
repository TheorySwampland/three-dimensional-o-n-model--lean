module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion.Support

/-! Uniform single-root bounds and strictly superlinear ordinary
growth follow from the price bound at ordinary records. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion

open MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Charge (Regular)
open Scaling.Thermal.Length
open Region.Suffix (Bound)

variable {l : ℕ} {α θ C : ℝ}

theorem Step.lower (h : Step l α θ C) (hl : 4 ≤ l)
    (hα : 0 < α) (hα' : α < 1/12) (hθ : 0 < θ) (hb : Bound l α) :
    ∃ A : ℝ, 0 < A ∧ ∀ s : ℕ, 1 ≤ s → Regular (X betaChi) (1+3*α) A s := by
  obtain ⟨B,hB,hB',hw⟩ := supported hl (by norm_num : (0:ℝ)<1/432)
  obtain ⟨D,hD⟩ := h.history hl hα hα' hθ hb hB hB' fun i hi =>
    hw i (axial_double (one_le_pow₀ one_le_two) hi)
  exact regular (by positivity) hD

theorem growth (hl : 4 ≤ l) (h : ∀ α : ℝ, 0 < α → α < 1/2 → Bound l α) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ s : ℕ, 1 ≤ s → Regular (X betaChi) (1+δ) C s := by
  obtain ⟨α,θ,C,hα,hα',hθ,_,hs⟩ := step hl
  obtain ⟨A,hA,hg⟩ := hs.lower hl hα hα' hθ (h α hα (by linarith))
  exact ⟨3*α,A,by positivity,hA,hg⟩

/-- A single, fixed ordinary record slope suffices for both conclusions. -/
theorem complete (hl : 4 ≤ l) :
    ∃ α : ℝ, 0 < α ∧ α < 1/12 ∧ (Bound l α →
      (∀ ν : ProbabilityMeasure (SpinConfiguration 2), IsFreeBoundaryState betaChi ν →
        SingleRoot ν) ∧
      ∃ A : ℝ, 0 < A ∧ ∀ s : ℕ, 1 ≤ s → Regular (X betaChi) (1+3*α) A s) := by
  obtain ⟨α,θ,C,hα,hα',hθ,_,hs⟩ := step hl
  refine ⟨α,hα,hα',fun hb => ⟨?_,hs.lower hl hα hα' hθ hb⟩⟩
  obtain ⟨D,hD⟩ := hs.price hl hθ hb
  exact fun _ hν => Region.Suffix.root hν hl hD

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion
