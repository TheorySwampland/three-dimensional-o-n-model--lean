module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six.Bias

/-! The bound on twist gives a six-pair exponent strictly above
three. In particular a cubic bias on the two-color joint crossing
probability is absorbed by choosing the ratio of radii first. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six

open Filter MeasureTheory Stress.Fixed.Gap
open NonGaussian (betaChi)

theorem all_of_twist (ht : Current.BoundedTwist) :
    ∃ a : ℝ, 3 < a ∧ BoundAll a :=
  jointAll.of_twist ht

theorem of_twist (ht : Current.BoundedTwist) :
    ∃ a : ℝ, 3 < a ∧ BandBound a :=
  joint.of_twist ht

theorem joint_of_twist (ht : Current.BoundedTwist) {d C ε : ℝ}
    (hd : d ≤ 3) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ᶠ t : ℕ in atTop, ∀ L : ℕ, 64*(64*t) ≤ L → r ≤ (L:ℝ)/t →
      C * ((L:ℝ)/t)^d * (Delete.Bond.law (fun _ => betaChi)
        (punctured t (4*L))).toMeasure.real (three t L 0 ∩ three t L 1) ≤ ε := by
  obtain ⟨a,ha,h⟩ := of_twist ht
  exact h.joint_small (hd.trans_lt ha) hC hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six
