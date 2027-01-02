module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Level
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The mark gain cancels the rescaled volume exactly. The same geometric ratio then bounds the last shell and the sum of all earlier ones. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Network Network.Flow Network.Flow.Room
open QFTInfra.Foundation (Point radius)
open Network.Flow.Mark.Book (sphere)
open Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route (hit)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ}
    {q s : Flow.Sphere} {w : Flow.Family} {y : Point 2} {L R : ℝ} {n : ℕ}

set_option maxHeartbeats 850000

open Finset
open Real (exp)
local notation "ρ₀" => exp (-(1/2 : ℝ))

theorem half_decay : ρ₀ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)

theorem layer_sum (n : ℕ) : ∑ j ∈ range n, ρ₀ ^ j ≤ (1-ρ₀)⁻¹ := by
  have hs := summable_geometric_of_lt_one (Real.exp_pos _).le half_decay
  exact (hs.sum_le_tsum _ (fun _ _ => (pow_pos (Real.exp_pos _) _).le)).trans_eq
    (tsum_geometric_of_lt_one (Real.exp_pos _).le half_decay)

theorem layer_cancel {B : ℝ} (hB : 0 < B) (R : ℝ) (n : ℕ) :
    layerRate B ^ n * (R * B^n)^3 = R^3 * ρ₀^n := by
  have he : ((B⁻¹)^3)^n * (B^n)^3 = 1 := by
    rw [← pow_mul,← pow_mul,Nat.mul_comm,inv_pow,inv_mul_cancel₀ (by positivity)]
  rw [layerRate,mul_pow,mul_pow]
  calc
    _ = R^3 * ρ₀^n * (((B⁻¹)^3)^n * (B^n)^3) := by ring
    _ = _ := by rw [he,mul_one]

theorem Level.remainder (h : Level F T R q y n) (hq : q.1 = 0) :
    layerRate F.ratio.val ^ n * (QFTInfra.Foundation.radius y)⁻¹ ^ 3 ≤
      (margin F T R * F.ratio.val)^3 * q.2.val^3 * (QFTInfra.Foundation.radius y)⁻¹^6 := by
  have hu := h.upper
  have hlo := h.lower
  rw [hq,sub_zero,top_val] at hu
  rw [hq,sub_zero] at hlo
  have hy := (mul_pos (margin_pos ..) (Room.top F.ratio q n).2.property).trans_le hlo
  have hr : 0 < F.ratio.val := F.ratio.property
  have hm := margin_pos F T R
  have hv : 0 < q.2.val := q.2.property
  have h₁ : layerRate F.ratio.val^n * (QFTInfra.Foundation.radius y)^3 ≤
      (margin F T R * F.ratio.val)^3 * q.2.val^3 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le hu 3) (pow_pos (layer_pos hr) _).le).trans ?_
    rw [mul_pow (margin F T R * F.ratio.val),mul_left_comm,
      layer_cancel hr q.2.val n]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_pos hv _).le
      (pow_le_one₀ (Real.exp_pos _).le half_decay.le)) (pow_pos (mul_pos hm hr) _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (pow_pos (inv_pos.mpr hy) _).le)
  exact le_of_eq (by field_simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
