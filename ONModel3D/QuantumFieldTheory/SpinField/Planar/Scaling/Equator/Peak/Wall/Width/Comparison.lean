module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Third
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Orbit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A coherent radial family with fifth-order growth has uniformly
comparable plane and radial norms at the same radius. Neither the
growth constant nor the starting exterior radius enters the comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width

open Set Real
open Thermal.Dose.Transport.Physical (Heats radial)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {x : ℝ → H} {B : ℝ} (h : Coherent J l p x) (hh : Heats J l p)
include h hh

private theorem ordered {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (hab : a ≤ b)
    (he : c^2 = a*b) : ‖x c‖^2 ≤ ‖x a‖ * ‖x b‖ := by
  have hb := ha.trans_le hab
  have hac : a ≤ c := le_of_sq_le_sq (by rw [he,sq]; exact mul_le_mul_of_nonneg_left hab ha.le) hc.le
  have hcb : c ≤ b := le_of_sq_le_sq (by rw [he,sq]; exact mul_le_mul_of_nonneg_right hab hb.le) hb.le
  have hr : a/c ∈ Ioc (0:ℝ) 1 := ⟨div_pos ha hc,div_le_one_of_le₀ hac hc.le⟩
  have hmid : ⟪x a,x b⟫_ℂ = ⟪x c,x c⟫_ℂ := by
    rw [h hc hcb,show c/b = a/c from (div_eq_div_iff hb.ne' hc.ne').mpr (by rwa [← sq]),
      hh.radial_symmetric hr,← h ha hac]
  have hi := norm_inner_le_norm (𝕜 := ℂ) (x a) (x b)
  rwa [hmid,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm] at hi

theorem Coherent.geometric (a : ℝ) (ha : 0 < a) (b : ℝ) (hb : 0 < b) (c : ℝ)
    (hc : 0 < c) (he : c^2 = a*b) : ‖x c‖^2 ≤ ‖x a‖ * ‖x b‖ := by
  rcases le_total a b with hab | hba
  · exact ordered h hh ha hc hab he
  rw [mul_comm]
  exact ordered h hh hb hc hba (he.trans (mul_comm ..))

theorem Coherent.log_convex (u v : ℝ) :
    ‖x (exp u)‖^2 ≤ ‖x (exp (u+v))‖ * ‖x (exp (u-v))‖ := by
  refine h.geometric hh _ (exp_pos _) _ (exp_pos _) _ (exp_pos _) ?_
  rw [sq,← exp_add,← exp_add]
  congr 1
  ring

theorem Coherent.growth (hB : ∀ s ∈ Ioc (0:ℝ) 1, s^5 * ‖x s‖ ≤ B)
    {a b d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hd : b ≤ d*a) :
    ‖x a‖ ≤ d^5 * ‖x b‖ :=
  fifth_growth (g := fun t => ‖x t‖) (fun _ _ => norm_nonneg _) (h.geometric hh) hB ha hab hd

/-- The plane mirror controls the entire radial norm with one constant
valid at all peaks and in all physical spaces. -/
theorem Coherent.output_lower (hB : ∀ s ∈ Ioc (0:ℝ) 1, s^5 * ‖x s‖ ≤ B)
    {t : ℝ} (ht : 0 < t) : ‖x t‖ ≤ 3^10 * ‖output J l p t (x t)‖ := by
  have ht₃ : t ≤ 3*t := by linarith only [ht]
  have h₁ := h.growth hh hB ht ht₃ (d := 3) le_rfl
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  rw [h ht ht₃,show t/(3*t) = 1/3 by field_simp,mul_pow] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (radial_third hh t (x t)) (sq_nonneg _))
  rcases (norm_nonneg (x t)).eq_or_lt with h₀ | h₀
  · rw [← h₀]
    exact mul_nonneg (by norm_num) (norm_nonneg _)
  exact le_of_mul_le_mul_left (by rw [← sq]; exact h₃.trans_eq (by ring)) h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width
