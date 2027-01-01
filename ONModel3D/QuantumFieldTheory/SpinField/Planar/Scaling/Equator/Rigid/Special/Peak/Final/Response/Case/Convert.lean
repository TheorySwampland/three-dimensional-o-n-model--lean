module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Balance.Rough
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Put the normalized estimate and the aperture correction on a common
scale, reserving an arbitrary positive power for changes of unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set Filter
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Moment.Trial (Resources Length)
open scoped Topology ContDiff

namespace Parameter

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control} {F : Frame} {w : Window}
    {m k j : ℕ} {x y c : Point 2} {J : Site → ℝ} {i : Fin 3}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E → Point 2 → ℝ} {r : E}
    {f g Ω : Point 2 → ℝ} {B D K L M U V H R α β δ e p s t u v d a l ℓ ρ q₀ C η : ℝ}

variable {T : Design F.ν G} {X : Choice T m p C}
  {A N P Q t₀ d₀ : ℝ}

theorem convert_price {y₀ y₁ y₂ κ : ℝ} (hb : 0 < B) (hp : 4*p ≤ κ) (hk : 0 < κ)
    (hD : 0 ≤ D) (hH : 0 ≤ H) (hU : 1 ≤ U)
    (he : y₁ = (B^2)⁻¹*y₂)
    (h₁ : |y₂| ≤ Unit.total a B p ^ 2 * D * U)
    (h₂ : |y₁-y₀| ≤ H*a^2*(B^2)⁻¹) :
    |y₀| ≤ (D+H)*Balance.unit a B κ*U := by
  have hu := zero_le_one.trans hU
  have hs := stretch hb hp a
  have h₀ := abs_sub_le y₀ y₁ 0
  rw [sub_zero,sub_zero,abs_sub_comm] at h₀
  refine h₀.trans ?_
  rw [add_mul,add_mul,add_comm (D*_ * _)]
  refine add_le_add ?_ ?_
  · refine h₂.trans ?_
    have hh := one_le_mul_of_one_le_of_one_le (one_le_fee hb hk) hU
    refine (le_mul_of_one_le_right (by positivity : 0 ≤ H*a^2*(B^2)⁻¹) hh).trans_eq ?_
    unfold Balance.unit
    ring
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < (B^2)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs hD) hu)) (by positivity)).trans_eq ?_
  unfold Balance.unit
  ring

def wideFee {T : Design ν G} (X : Choice T m p C) (D H : ℝ) :=
  envelopeCost X D H + shiftCost X D H

theorem wide_pos (X : Choice T m p C) (hD : 1 ≤ D) (hH : 1 ≤ H) :
    0 < wideFee X D H := add_pos (envelope_pos X hD hH) (shift_pos X hD hH)

theorem convert_wide {y₀ y₁ y₂ κ : ℝ} (X : Choice T m p C) (hD : 1 ≤ D) (hH : 1 ≤ H)
    (hd : Range B ρ L c x d) (hp : 4*p ≤ κ) (hk : 0 < κ)
    (he : y₁ = (B^2)⁻¹*y₂)
    (h₁ : |y₂| ≤ Unit.total a B p ^ 2 * envelopeCost X D H * L^lengthPower T m *
      exp (spatialPower T*Balance.profile ρ c x))
    (h₂ : |y₁-y₀| ≤ shiftCost X D H*a^2*(B^2)⁻¹) :
    |y₀| ≤ Balance.measure a B κ (wideFee X D H) L (lengthPower T m) *
      exp (spatialPower T*Balance.profile ρ c x) := by
  let E := exp (spatialPower T*Balance.profile ρ c x)
  have hu : 1 ≤ L^lengthPower T m * E :=
    one_le_mul_of_one_le_of_one_le (one_le_rpow hd.size (zero_le_one.trans (length_one ..)))
      (one_le_exp (mul_nonneg (zero_le_one.trans (spatial_one _)) (profile_pos hd.unit c x)))
  rw [mul_assoc (_ * envelopeCost X D H)] at h₁
  refine (convert_price hd.positive hp hk (envelope_pos X hD hH).le
    (shift_pos X hD hH).le hu he h₁ h₂).trans ?_
  have he' := mul_nonneg (wide_pos X hD hH).le (Balance.unit_nonneg a hd.positive κ)
  refine (le_mul_of_one_le_left (mul_nonneg he' (zero_le_one.trans hu))
    (length_one T m)).trans_eq ?_
  unfold Balance.measure wideFee E
  ring

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
