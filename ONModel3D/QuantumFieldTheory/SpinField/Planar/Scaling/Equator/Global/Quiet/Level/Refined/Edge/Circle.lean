module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Lobe
import Mathlib.Tactic.Positivity

/-! Normalize a circular rim by an orientation-preserving similarity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Metric Set Corner.Thin Bow.Fan

variable {c p q x y : ℂ} {X Y : Set ℂ} {ρ C h : ℝ}

open Bow.Fan (direction)

def point (c : ℂ) (ρ : ℝ) (x : ℂ) := ρ⁻¹ • (x-c)

theorem point_dist (hρ : 0 < ρ) :
    dist (point c ρ x) (point c ρ y) = ρ⁻¹ * dist x y := by
  rw [point,point,dist_smul₀,Real.norm_of_nonneg (by positivity),dist_sub_right]

theorem point_norm (hρ : 0 < ρ) : ‖point c ρ x‖ = ρ⁻¹ * dist x c := by
  rw [point,norm_smul,Real.norm_of_nonneg (by positivity),dist_eq_norm]

theorem point_direction (hρ : 0 < ρ) :
    ‖point c ρ x‖⁻¹ • point c ρ x = direction c x := by
  rw [point_norm hρ,point,smul_smul,mul_inv_rev,inv_inv,mul_assoc,
    mul_inv_cancel₀ hρ.ne',mul_one,direction,dist_eq_norm]

theorem point_end (hρ : 0 < ρ) (he : dist p c = ρ) :
    ‖point c ρ p‖ = 1 ∧ point c ρ p = direction c p := by
  have hn : ‖point c ρ p‖ = 1 := by rw [point_norm hρ,he,inv_mul_cancel₀ hρ.ne']
  exact ⟨hn,by simpa only [hn,inv_one,one_smul] using (point_direction (x := p) (c := c) hρ)⟩

theorem point_ne (hρ : 0 < ρ) (hpq : p ≠ q) : point c ρ p ≠ point c ρ q :=
  dist_pos.mp (by rw [point_dist hρ]; exact mul_pos (by positivity) (dist_pos.mpr hpq))

theorem point_side (hρ : 0 < ρ) (hp : dist p c = ρ) (hq : dist q c = ρ) :
    ‖point c ρ x‖⁻¹ • point c ρ x ∈ arc (point c ρ p) (point c ρ q) ↔ x ∈ side c p q := by
  rw [point_direction hρ,(point_end hρ hp).2,(point_end hρ hq).2]
  rfl

theorem point_lobe (hρ : 0 < ρ) (hr : ρ ≤ 1) (hh : 0 < h) (hx : x ∈ lobe c p q ρ C h) :
    point c ρ x ∈ wing (point c ρ p) (point c ρ q) C h ∧
    1*h ≤ min (dist (point c ρ p) (point c ρ x)) (dist (point c ρ q) (point c ρ x)) := by
  simp only [wing,mem_ofPred_eq]
  rw [point_dist hρ,point_dist hρ,dist_comm p x,dist_comm q x,
    ← mul_min_of_nonneg _ _ (by positivity : 0 ≤ ρ⁻¹),point_norm hρ]
  refine ⟨?_,?_⟩
  · have he : ρ⁻¹ * dist x c - 1 = ρ⁻¹ * (dist x c - ρ) := by
      rw [mul_sub,inv_mul_cancel₀ hρ.ne']
    rw [he,abs_mul,abs_of_pos (inv_pos.mpr hρ),mul_left_comm (C*h)]
    exact mul_le_mul_of_nonneg_left hx.1 (inv_pos.mpr hρ).le
  rw [one_mul,le_inv_mul_iff₀ hρ]
  exact (mul_le_of_le_one_left hh.le hr).trans hx.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
