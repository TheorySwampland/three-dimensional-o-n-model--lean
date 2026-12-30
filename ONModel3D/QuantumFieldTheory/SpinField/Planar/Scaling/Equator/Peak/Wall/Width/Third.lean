module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Reading
import Mathlib.Tactic.NormNum

/-! The radial contraction by one third starts with a half step of
conjugate heat. Two such half steps give the full heat seen by the
mirror. This bounds the radial contraction by a single plane norm. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width

open Set
open Thermal.Dose.Transport.Physical (Heats radial)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}

theorem radial_third (h : Heats J l p) (t : ℝ) (x : H) :
    ‖radial J l p (1/3) x‖^2 ≤ ‖x‖ * ‖output J l p t x‖ := by
  have hr : (1/3:ℝ) ∈ Ioc (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have ha : 0 ≤ (1/2:ℝ) := by norm_num
  have h₁ : ‖radial J l p (1/3) x‖ ≤ ‖J.push (p (1/2)) x‖ := by
    rw [← h.radial_swap hr,show (1-1/3)/(1+1/3:ℝ) = 1/2 by norm_num]
    exact (h.contract _ ha _).trans_eq ((l _).norm_map _)
  have h₂ : ⟪x,J.push (p 1) x⟫_ℂ = ⟪J.push (p (1/2)) x,J.push (p (1/2)) x⟫_ℂ := by
    rw [← h.push_symmetric ha,h.push_add ha ha,add_halves]
  have h₃ := norm_inner_le_norm (𝕜 := ℂ) x (J.push (p 1) x)
  rw [h₂,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm] at h₃
  rw [output,(l _).norm_map]
  exact (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width
