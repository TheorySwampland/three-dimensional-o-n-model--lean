module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Critical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Regular

/-! Two local charge records suffice for the critical periodic
test at a prescribed ratio drop. The enlargement is fixed before
the ratio of the radii, and the loss grows at most cubically. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production

open Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open PhaseDiagram.Threshold (Side)
open NonGaussian
open Qualification (amplitude)

theorem periodic_power {ρ F ξ : ℝ} (hρ : 2 ≤ ρ) (hh : ρ < 3)
    (hF : 1 ≤ F) (hξ : 0 < ξ) :
    ∃ ε > (0:ℝ), ∃ L₀ : ℕ, 128 ≤ L₀ ∧ ∀ L ≥ L₀,
      ∃ H > (0:ℝ), ∀ k j r s l B : ℕ,
      4 ≤ l → l < L → L * 2^j ≤ s →
      1 ≤ r → 12*r ≤ 2^j → r ∣ 2^j → 2^j ≤ 2^k * r →
      Charge.Regular (amplitude (XY.freeState betaChi)) (-ρ) F r →
      Charge.Regular (amplitude (XY.freeState betaChi)) (-ρ) F (2^j) →
      relative betaChi (2^j) ≤ ε * relative betaChi r →
      ∀ᶠ P : Side in atTop, Region.Labels P ξ (H * ((2:ℝ)^k)^3) s (2^j) l L B := by
  obtain ⟨U,hU,m,h⟩ := Moment.uniform hρ hh hF
  exact periodic_power_of_clock (zero_le_two.trans hρ) hh hF hξ hU h

theorem periodic {ρ F ξ : ℝ} (hρ : 2 ≤ ρ) (hh : ρ < 3)
    (hF : 1 ≤ F) (hξ : 0 < ξ) :
    ∃ ε > (0:ℝ), ∃ L₀ : ℕ, 128 ≤ L₀ ∧ ∀ L ≥ L₀,
      ∃ H : ℕ → ℝ, (∀ k, 0 < H k) ∧ ∀ k j r s l B : ℕ,
      4 ≤ l → l < L → L * 2^j ≤ s →
      1 ≤ r → 12*r ≤ 2^j → r ∣ 2^j → 2^j ≤ 2^k * r →
      Charge.Regular (amplitude (XY.freeState betaChi)) (-ρ) F r →
      Charge.Regular (amplitude (XY.freeState betaChi)) (-ρ) F (2^j) →
      relative betaChi (2^j) ≤ ε * relative betaChi r →
      ∀ᶠ P : Side in atTop, Region.Labels P ξ (H k) s (2^j) l L B := by
  obtain ⟨U,hU,m,h⟩ := Moment.uniform hρ hh hF
  exact periodic_of_clock (zero_le_two.trans hρ) hh hF hξ hU h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production
