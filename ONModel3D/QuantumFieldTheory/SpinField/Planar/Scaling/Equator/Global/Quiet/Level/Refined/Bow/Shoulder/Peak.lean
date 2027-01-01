module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The critical point of a circular wave is reached before
half of the allowed angle. Its value is the Euclidean length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder

open Real Set
open Bow.Fan (along across)

variable {P Q u R b : ℝ} {x : ℂ}

theorem Sector.peak (s : Sector P Q u) (hq : 0 ≤ Q)
    (hr : 0 ≤ R) (he : P^2+Q^2 = R^2) :
    ∃ v ∈ Icc 0 u, wave P Q v = R := by
  let f (v : ℝ) := Q*cos v-P*sin v
  have hf : Continuous f :=
    (continuous_const.mul continuous_cos).sub (continuous_const.mul continuous_sin)
  have hu := s.angle
  have hs := Bow.sin_lower (show u/2 ∈ Icc 0 (π/2) from
    ⟨(half_pos hu.1).le,div_le_div_of_nonneg_right hu.2 two_pos.le⟩)
  have hp : 0 ≤ P := by linarith only [s.large]
  have hl : f (u/2) ≤ 0 := by
    unfold f
    linarith only [mul_le_mul s.large hs (half_pos (half_pos hu.1)).le hp,hu.1,
      mul_le_of_le_one_right hq (cos_le_one (u/2)),(abs_le.mp s.small).2]
  have hh : 0 ≤ f 0 := by simpa [f] using hq
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc' (half_pos hu.1).le hf.continuousOn
    (show 0 ∈ Icc (f (u/2)) (f 0) from ⟨hl,hh⟩)
  have ht : v ∈ Icc 0 u := ⟨hv.1,by linarith only [hv.2,hu.1]⟩
  have hc := cos_nonneg_of_mem_Icc (show v ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith only [hv.1,pi_pos],by linarith only [hv.2,hu.2]⟩)
  have ha : 0 ≤ wave P Q v := add_nonneg (mul_nonneg hp hc)
    (mul_nonneg hq (sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans hu.2)))
  refine ⟨v,ht,(sq_eq_sq₀ ha hr).mp ?_⟩
  have hb : f v ^ 2 = 0 := by rw [hv',zero_pow two_ne_zero]
  unfold f at hb
  unfold wave
  linear_combination (P^2+Q^2) * sin_sq_add_cos_sq v + he - hb

theorem Sector.slope (s : Sector P Q u) (hq : Q ≤ 0) (v : ℝ) (hv : v ∈ Icc 0 u) :
    wave P Q v ≤ P := by
  have hp : 0 ≤ P := by linarith only [s.large]
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hq
    (sin_nonneg_of_nonneg_of_le_pi hv.1 (hv.2.trans s.angle.2)))).trans
    (mul_le_of_le_one_right hp (cos_le_one _))

theorem along_bound (x : ℂ) (b : ℝ) : |along x b| ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _),sq_abs,← Fan.across_sq x b]
  exact le_add_of_nonneg_right (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder
end
