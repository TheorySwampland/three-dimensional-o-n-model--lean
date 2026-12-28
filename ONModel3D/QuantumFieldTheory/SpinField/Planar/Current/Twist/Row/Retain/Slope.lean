module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Quiet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Record.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion

/-! A bound at the one record slope of the step estimate controls
prices on all radii and forces ordinary growth above three halves. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion

open NonGaussian (betaChi)
open NonGaussian.Charge (Regular)
open Scaling.Thermal.Length (X)

variable {l : ℕ} {α θ C : ℝ}

theorem Step.slope (h : Step l α θ C) (hl : 4 ≤ l)
    (hα : 0 < α) (hα' : α < 1/12) (hθ : 0 < θ) (hb : Region.Suffix.Bound l α) :
    ∃ K η A : ℝ, (∀ s : ℕ, 1 ≤ s → Region.price l s ≤ K) ∧
      0 < η ∧ 1 ≤ A ∧ ∀ s : ℕ, Regular (X betaChi) (3/2+η) A s := by
  obtain ⟨D,hD⟩ := h.price hl hθ hb
  obtain ⟨K,_,hp⟩ := Region.Suffix.dyadic hl hl hD
  obtain ⟨H,hH,hu⟩ := h.lower hl hα hα' hθ hb
  have ha : 0 < 3*α := by positivity
  have hq := Aperture.Quiet.of_superlinear hl hp ha hH hu
  obtain ⟨η,A,hη,hA,hg⟩ := Aperture.Record.of_price hl hp ha hH hu hq
  exact ⟨K,η,A,hp,hη,hA,hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion
