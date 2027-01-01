module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Convert
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On a fixed compact scale interval the aperture comparison costs
only a constant after normalization. -/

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


def shortFee {T : Design ν G} (X : Choice T m p C) (D H : ℝ) :=
  (nearCost X D H * 2^nearPower T m + shiftCost X D H)*48

theorem short_pos (X : Choice T m p C) (hD : 1 ≤ D) (hH : 1 ≤ H) :
    0 < shortFee X D H := by
  have he := near_pos X hD hH
  have hh := shift_pos X hD hH
  unfold shortFee
  positivity

theorem convert_short {y₀ y₁ y₂ : ℝ} (X : Choice T m p C) (hD : 1 ≤ D) (hH : 1 ≤ H)
    (hb : B ∈ Icc (1/2:ℝ) 10) (hℓ : 1 ≤ ℓ)
    (he : y₁ = (B^2)⁻¹*y₂)
    (h₁ : |y₂| ≤ Unit.total a B p ^ 2 * nearCost X D H * (ℓ/B)^nearPower T m)
    (h₂ : |y₁-y₀| ≤ shiftCost X D H*a^2*(B^2)⁻¹) :
    |y₀| ≤ shortFee X D H*a^2*ℓ^nearPower T m := by
  have hp : 4*p ≤ 1 := by linarith only [X.p_range.2,T.small.2]
  have hb' : 0 < B := by linarith only [hb.1]
  have hl := zero_lt_one.trans_le hℓ
  have hc := near_pos X hD hH
  have hn := zero_le_one.trans (near_one T m)
  have hd := shift_pos X hD hH
  have hi : B⁻¹ ≤ 2 := (inv_le_comm₀ hb' two_pos).mpr (by rw [← one_div]; exact hb.1)
  have h₀ := rpow_le_rpow (div_nonneg hl.le hb'.le)
    (show ℓ/B ≤ 2*ℓ by rw [div_eq_mul_inv,mul_comm 2]; gcongr) hn
  rw [mul_rpow zero_le_two hl.le] at h₀
  have ht : |y₂| ≤ Unit.total a B p^2 * (nearCost X D H*2^nearPower T m) * ℓ^nearPower T m :=
    h₁.trans ((mul_le_mul_of_nonneg_left h₀ (mul_nonneg (sq_nonneg _) hc.le)).trans_eq (by ring))
  refine (convert_price hb' hp one_pos (by positivity) hd.le (one_le_rpow hℓ hn)
    he ht h₂).trans ?_
  have hu : Balance.unit a B 1 ≤ a^2 * 48 := by
    rw [Balance.unit,rpow_one,rpow_neg_one,← inv_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul (pow_le_pow_left₀ (by positivity) hi 2)
      (add_le_add hb.2 hi) (by positivity) (by norm_num)).trans (by norm_num)) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity))
    (by positivity)).trans_eq ?_
  unfold shortFee
  ring

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
