module

public import ONModel3D.StatisticalMechanics.Cylinder.Reading.Measurable

public import ONModel3D.StatisticalMechanics.Cylinder.Truncation.Mass
public import ONModel3D.StatisticalMechanics.Cylinder.ZeroMode.Geometric

/-! The limiting coordinate twist preserves the common reference measure for all aspect ratios. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Truncation

open MeasureTheory Filter Hellinger
open Mehler (Label)
open Restriction (H)
open scoped Topology ComplexConjugate BoundedContinuousFunction

variable {N L : ℕ+} {S : Finset Label} {r R M : ℕ} {ρ β : ℝ}
  {g : H N} {x : Rotor.Field N} {τ : Momentum → ℂ}

theorem shifted_preserving (S : Finset Label) (g : H N) (x : Rotor.Field N) (hn : ∀ k, ‖τ k‖ = 1) :
    MeasurePreserving (shifted g x τ) (reference N S) (reference N S) :=
  (ZeroMode.turn_preserving g⁻¹ x).prod
    (Ratio.turn_preserving (τ := fun k => conj (τ k)) S g⁻¹ (fun k => by simp [hn]))

theorem forward_preserving (S : Finset Label) (g : H N) (x : Rotor.Field N) (hn : ∀ k, ‖τ k‖ = 1) :
    MeasurePreserving (forward g x τ) (reference N S) (reference N S) :=
  (ZeroMode.affine_preserving g x).prod (Ratio.turn_preserving S g hn)

theorem forward_shifted (g : H N) (x : Rotor.Field N) (hn : ∀ k, ‖τ k‖ = 1) (p : Space N S) :
    forward g x τ (shifted g x τ p) = p := by
  have he := Ratio.turn_inverse (τ := fun k => conj (τ k)) g⁻¹ (by simp [hn]) p.2
  simp only [inv_inv, starRingEnd_self_apply] at he
  simp only [shifted, forward, ZeroMode.affine_eq_undo, ZeroMode.undo_turn, he]

theorem unit (N : ℕ+) (S : Finset Label) (hρ : 0 < ρ) (hr : 0 < r) :
    (∫ p, amplitude ρ r p ^ 2 ∂reference N S) = 1 := by
  rw [amplitude, square, ZeroMode.integral_square N hρ hr, Ratio.integral_square N S hr, one_mul]

theorem mixed (N : ℕ+) (S : Finset Label) (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 < R) :
    (∫ p, amplitude ρ r p * amplitude ρ R p ∂reference N S) =
      ZeroMode.mass N r R * cross N S r R := by
  rw [amplitude, amplitude, overlap, ZeroMode.mixed N hρ hr hR]
  rfl

def paired (S : Finset Label) (ρ : ℝ) (r : ℕ) (g : H N) (x : Rotor.Field N)
    (τ : Momentum → ℂ) : ℝ :=
  ∫ p, amplitude ρ r p * amplitude ρ r (shifted g x τ p) ∂reference N S

theorem paired_forward (S : Finset Label) (ρ : ℝ) (r : ℕ) (g : H N) (x : Rotor.Field N)
    (hn : ∀ k, ‖τ k‖ = 1) :
    paired S ρ r g x τ =
      ∫ p, amplitude ρ r p * amplitude ρ r (forward g x τ p) ∂reference N S := by
  let _ := Reading.borel_space N S
  exact flip (continuous_shifted S g x τ) (forward_preserving S g x hn) (shifted_forward g x hn)
    (continuous_amplitude N S ρ r)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Truncation
end
