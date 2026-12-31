module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Definition
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! On crossing from a central disk to the outside of another
disk, test the side of the change on the central circumference.
Both disk centres lie strictly inside the opposite disks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Metric Set Real

def foot (c : ℂ) (ρ : ℝ) (x : ℂ) := c + ρ • direction c x

variable {c b x y : ℂ} {ρ : ℝ}

theorem foot_norm (he : x ≠ c) (hr : 0 < ρ) :
    dist (foot c ρ x) c = ρ := by
  rw [dist_eq_norm,foot,add_sub_cancel_left,direction,norm_smul,norm_smul,
    Real.norm_of_nonneg hr.le,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_pos_iff.mpr (sub_ne_zero.mpr he)).ne',mul_one]

theorem foot_eq (hx : dist x c = ρ) (hr : 0 < ρ) : foot c ρ x = x := by
  rw [dist_eq_norm] at hx
  rw [foot,direction,hx,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  abel

theorem toward {t : ℝ} (hp : c ∈ ball b ρ) (hy : dist y b ≤ ρ) (ht : t ∈ Ico (0:ℝ) 1) :
    c + t • (y-c) ∈ ball b ρ := by
  rw [mem_ball,dist_eq_norm,show c + t • (y-c) - b = (1-t) • (c-b) + t • (y-b) by module]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le),
    Real.norm_of_nonneg ht.1,← dist_eq_norm,← dist_eq_norm]
  linarith only [mul_lt_mul_of_pos_left (mem_ball.mp hp) (sub_pos.mpr ht.2),
    mul_le_mul_of_nonneg_left hy ht.1]

theorem outward (hp : c ∈ ball b ρ) (hx : x ∈ ball c ρ) (hn : x ∉ ball b ρ) :
    ρ < dist (foot c ρ x) b := by
  have he : x ≠ c := fun e => hn (e.symm ▸ hp)
  rw [mem_ball,dist_eq_norm] at hx
  have ho := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hr := ho.trans hx
  by_contra! h
  have hl := toward hp h (t := ‖x-c‖/ρ)
    ⟨(div_pos ho hr).le,(div_lt_one hr).mpr hx⟩
  rw [foot,add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ hr.ne',
    direction,smul_smul,mul_inv_cancel₀ ho.ne',one_smul] at hl
  apply hn
  convert hl using 1
  abel

theorem inward (hp : c ∈ ball b ρ) (hx : x ∉ ball c ρ) (hy : x ∈ ball b ρ) :
    foot c ρ x ∈ ball b ρ := by
  have hr := dist_nonneg.trans_lt (mem_ball.mp hp)
  rcases (le_of_not_gt fun h => hx (mem_ball.mpr h)).eq_or_lt with he|he
  · rwa [foot_eq he.symm hr]
  rw [dist_eq_norm] at he
  have ho := hr.trans he
  rw [foot,direction,smul_smul,← div_eq_mul_inv]
  exact toward hp (mem_ball.mp hy).le ⟨(div_pos hr ho).le,(div_lt_one ho).mpr he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
