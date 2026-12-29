module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Sum
public import Mathlib.Tactic.FieldSimp

/-! Compare the positive half-space term with the plane error and remove the finite width at a fixed height first. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Filter
open scoped Topology

theorem upper {η : ℝ} (hη : 0 < η) :
    ∃ C ≥ (0:ℝ), ∀ t : ℝ, 1 ≤ t →
      Summable (fun y : Fin 2 → ℤ => t^(-1+η) * (t^2 + ‖y‖^2)^(-2-η)) ∧
      (∑' y : Fin 2 → ℤ, t^(-1+η) * (t^2 + ‖y‖^2)^(-2-η)) ≤ C * t^(-3-η) := by
  obtain ⟨D,hD,h⟩ := plane_sum (p := 4 + 2*η) (by linarith)
  refine ⟨(2:ℝ)^(2+η) * D,by positivity,fun t ht => ?_⟩
  have ht' : 0 < t := zero_lt_one.trans_le ht
  obtain ⟨hs,hb⟩ := h t ht
  let B := t^(-1+η) * (2:ℝ)^(2+η)
  have hB : 0 < B := by unfold B; positivity
  have he (y : Fin 2 → ℤ) : t^(-1+η) * (t^2 + ‖y‖^2)^(-2-η) ≤
      B * (t+‖y‖)^(-(4+2*η)) := by
    have hn : (t+‖y‖)^2 / 2 ≤ t^2 + ‖y‖^2 := by linarith only [sq_nonneg (t-‖y‖)]
    rw [show -(4+2*η) = (2:ℕ) * (-2-η) by push_cast; ring]
    unfold B
    rw [Real.rpow_natCast_mul (by positivity),mul_assoc]
    have hh := Real.rpow_le_rpow_of_nonpos (by positivity) hn (show -2-η ≤ 0 by linarith)
    rw [Real.div_rpow (by positivity) (by norm_num),
      show -2-η = -(2+η) by ring,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul,
      mul_comm _ ((2:ℝ)^(2+η))] at hh
    rw [show -2-η = -(2+η) by ring]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have hi := Summable.of_nonneg_of_le (fun _ => by positivity) he (hs.mul_left B)
  refine ⟨hi,(hi.tsum_le_tsum he (hs.mul_left B)).trans ?_⟩
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hb hB.le).trans_eq ?_
  rw [show -3-η = (-1+η)+(2-(4+2*η)) by ring,Real.rpow_add ht']
  unfold B
  ring

theorem contradict {K C η : ℝ} (hK : 0 < K) (_hC : 0 ≤ C) (hη : 0 < η)
    (h : ∀ᶠ t : ℕ in atTop, ∀ L : ℕ, 4*t ≤ L →
      K/(t:ℝ)^3 ≤ C/(t:ℝ)^4 + C*(t:ℝ)^(-3-η) + C*Real.sqrt (C/(L:ℝ))) : False := by
  have hz : Tendsto (fun n : ℕ => C/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₀ : Tendsto (fun n : ℕ => C*Real.sqrt (C/(n:ℝ))) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,mul_zero] using hz.sqrt.const_mul C
  have hs : Tendsto (fun t : ℕ => C/(t:ℝ) + C*(t:ℝ)^(-η)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero,Function.comp_apply] using hz.add
      (((tendsto_rpow_neg_atTop hη).comp tendsto_natCast_atTop_atTop).const_mul C)
  refine hK.not_ge (ge_of_tendsto hs ?_)
  filter_upwards [h,eventually_gt_atTop 0] with t ht ht'
  have ht₀ : 0 < (t:ℝ) := Nat.cast_pos.mpr ht'
  have hl : K/(t:ℝ)^3 ≤ C/(t:ℝ)^4 + C*(t:ℝ)^(-3-η) := by
    simpa only [add_zero] using le_of_tendsto_of_tendsto
      (tendsto_const_nhds (x := K/(t:ℝ)^3))
      (h₀.const_add (C/(t:ℝ)^4 + C*(t:ℝ)^(-3-η)))
      ((eventually_ge_atTop (4*t)).mono fun L hL => ht L hL)
  rw [div_le_iff₀ (by positivity)] at hl
  refine hl.trans_eq ?_
  rw [add_mul,mul_assoc (C:ℝ) _ (_^3),← Real.rpow_natCast _ 3,← Real.rpow_add ht₀,
    show -3-η + ((3:ℕ):ℝ) = -η by push_cast; ring,Real.rpow_natCast]
  congr 1
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
