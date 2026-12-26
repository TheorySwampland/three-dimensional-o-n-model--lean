module

public import ONModel3D.StatisticalMechanics.Cylinder.Truncation.Limit

/-! A single polynomial in the longer aspect ratio bounds the fourth moment for every finite set of modes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Truncation

open MeasureTheory Filter Hellinger
open Mehler (Label)
open Restriction (H)
open scoped Topology ComplexConjugate BoundedContinuousFunction

variable {N L : ℕ+} {S : Finset Label} {r R M : ℕ} {ρ β : ℝ}
  {g : H N} {x : Rotor.Field N} {τ : Momentum → ℂ}

theorem zero_density (N : ℕ+) (hρ : 0 < ρ) (hr : 0 < r) (hR : r ≤ R) :
    Density volume (ZeroMode.amplitude (N := N) ρ r) (ZeroMode.amplitude ρ R)
      ((R : ℝ) ^ Shape.d N) :=
  ⟨ZeroMode.continuous_amplitude _ _ _, ZeroMode.continuous_amplitude _ _ _,
    ZeroMode.amplitude_pos hρ hr, ZeroMode.amplitude_pos hρ (hr.trans_le hR),
    ZeroMode.integral_square N hρ hr, ZeroMode.integral_square N hρ (hr.trans_le hR),
    ZeroMode.integrable_ratio N hρ hr hR, ZeroMode.bound N hρ hr hR⟩

theorem all_density (N : ℕ+) (hρ : 0 < ρ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, r ≤ R → ∀ S : Finset Label,
      Density (reference N S) (amplitude ρ r) (amplitude ρ R) ((R:ℝ)^Shape.d N * C) := by
  obtain ⟨C,hC,h⟩ := Ratio.bound N hr
  refine ⟨C,hC,?_⟩
  intro R hR S
  have hb : Density (Ratio.reference N S) (Ratio.field r) (Ratio.field R) C :=
    ⟨Ratio.continuous_field N S _, Ratio.continuous_field N S _,
      Ratio.field_pos hr, Ratio.field_pos (hr.trans_le hR),
      Ratio.integral_square N S hr, Ratio.integral_square N S (hr.trans_le hR),
      Ratio.integrable_ratio N S hr hR, h R hR S⟩
  exact density (zero_density N hρ hr hR) hb

theorem shifted_density {K : ℝ}
    (h : Density (reference N S) (amplitude ρ r) (amplitude ρ R) K)
    (g : H N) (x : Rotor.Field N) (hn : ∀ k, ‖τ k‖ = 1) :
    Density (reference N S) (amplitude ρ r ∘ shifted g x τ)
      (amplitude ρ R ∘ shifted g x τ) K := by
  have := Reading.borel_space N S
  exact pull (continuous_shifted S g x τ) (shifted_preserving S g x hn) h

theorem tail_self (N : ℕ+) (S : Finset Label) (hr : 0 < r) : tail N S r r = 1 := by
  have he : cross N S r r = 1 := by
    simpa only [sq, cross] using Ratio.integral_square N S hr
  rw [tail, he, show (r+r)/2 = r by omega, add_self_div_two, sub_self, mul_zero,
    Real.exp_zero, div_one]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Truncation
end
