module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Plane.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The projected surface error sums to a strictly smaller power than
the positive half-space term. Removing the normal cutoff first and
then raising the height gives a contradiction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical MeasureTheory Filter Stress Reference Meet.Reading Finset
open Uniqueness.Rank.Radial.Wall.Read (space)
open Letter.Packet.Field Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Plane (Tangent lift plane_sum error forecast)
open LocalTest (regular)
open scoped Topology RealInnerProductSpace Classical

theorem spare_sum {d η : ℝ} (hd : 2 < d) (hη : 0 < η) :
    ∃ C ≥ (0:ℝ), ∀ t : ℝ, 1 ≤ t →
      Summable (fun y : Tangent => t^(-1+η) * (t^2+‖y‖^2)^(1-d-η)) ∧
      (∑' y : Tangent, t^(-1+η) * (t^2+‖y‖^2)^(1-d-η)) ≤ C * t^(3-2*d-η) := by
  let q := 2*(d-1+η)
  obtain ⟨B,hB,hb⟩ := plane_sum (p := q) (by unfold q; linarith only [hd,hη])
  refine ⟨2^(d-1+η)*B,by positivity,fun t ht => ?_⟩
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  obtain ⟨hs,hh⟩ := hb t ht
  have hp : 0 ≤ t^(-1+η) := Real.rpow_nonneg ht₀.le _
  have hrow (y : Tangent) : (t^2+‖y‖^2)^(1-d-η) ≤ 2^(d-1+η)*(t+‖y‖)^(-q) := by
    have h₁ : 0 < t+‖y‖ := by positivity
    have h₂ : (t+‖y‖)^2/2 ≤ t^2+‖y‖^2 := by nlinarith only [sq_nonneg (t-‖y‖)]
    have h₃ := Real.rpow_le_rpow_of_nonpos (by positivity) h₂
      (show 1-d-η ≤ 0 by linarith only [hd,hη])
    refine h₃.trans_eq ?_
    rw [Real.div_rpow (by positivity) zero_le_two,div_eq_mul_inv,← Real.rpow_neg zero_le_two,
      ← Real.rpow_natCast_mul h₁.le 2,mul_comm]
    congr 2
    · ring
    unfold q
    push_cast
    ring
  have hsum := Summable.of_nonneg_of_le (fun y => Real.rpow_nonneg (by positivity) _) hrow
    (hs.mul_left (2^(d-1+η)))
  refine ⟨hsum.mul_left _,?_⟩
  rw [tsum_mul_left]
  have h₄ := (hsum.tsum_le_tsum hrow (hs.mul_left _)).trans_eq tsum_mul_left
  refine (mul_le_mul_of_nonneg_left (h₄.trans
    (mul_le_mul_of_nonneg_left hh (by positivity))) hp).trans_eq ?_
  have h₅ : t^(3-2*d-η) = t^(-1+η)*t^(2-q) := by
    rw [← Real.rpow_add ht₀]
    congr 1
    unfold q
    ring
  rw [h₅]
  ring

theorem disproof {K C η s : ℝ} (hK : 0 < K) (hη : 0 < η)
    (h : ∀ᶠ t : ℕ in atTop, ∀ L : ℕ, 4*t ≤ L →
      K*(t:ℝ)^s ≤ C*(t:ℝ)^(s-1) + C*(t:ℝ)^(s-η) + C*Real.sqrt (C/(L:ℝ))) : False := by
  have hh : ∀ᶠ t : ℕ in atTop, K ≤ C*(t:ℝ)^(-(1:ℝ)) + C*(t:ℝ)^(-η) := by
    filter_upwards [h,eventually_ge_atTop 1] with t ht ht₁
    have ht₀ : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
    have hl : Tendsto (fun L : ℕ => C*(t:ℝ)^(s-1) + C*(t:ℝ)^(s-η) + C*Real.sqrt (C/(L:ℝ))) atTop
        (𝓝 (C*(t:ℝ)^(s-1) + C*(t:ℝ)^(s-η) + C*0)) := by
      refine tendsto_const_nhds.add (Tendsto.const_mul C ?_)
      have hq : Tendsto (fun L : ℕ => C/(L:ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa only [Real.sqrt_zero,Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hq
    have hw := ge_of_tendsto hl ((eventually_ge_atTop (4*t)).mono ht)
    rw [mul_zero,add_zero] at hw
    have hp := Real.rpow_pos_of_pos ht₀ s
    refine le_of_mul_le_mul_right (hw.trans_eq ?_) hp
    rw [sub_eq_add_neg,sub_eq_add_neg,Real.rpow_add ht₀,Real.rpow_add ht₀]
    ring
  have hl (a : ℝ) (ha : 0 < a) : Tendsto (fun t : ℕ => C*(t:ℝ)^(-a)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop ha).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
    rwa [mul_zero] at this
  have ht := (hl 1 one_pos).add (hl η hη)
  rw [add_zero] at ht
  exact hK.not_ge (ge_of_tendsto ht hh)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {F : regular v.fixed} {z : space Q Δ} (h : Joint Q)

theorem error_low (hd : 2 < d) (he : Spare v h d z F) :
    ∃ η > (0:ℝ), ∃ D ≥ (0:ℝ), ∀ᶠ t : ℕ in atTop, ∀ L : ℕ, ∀ᶠ M in atTop,
      |⟪forecast Q (lift v (Field.Plane.row M (error v F L)).val),
        Field.Plane.row M (face v.system h z t)⟫| ≤ D * (t:ℝ)^(3-2*d-η) := by
  obtain ⟨η,hη,C,hC,hc⟩ := he
  obtain ⟨B,hB,hb⟩ := spare_sum hd hη
  refine ⟨η,hη,C*B+1,by positivity,?_⟩
  filter_upwards [hc,eventually_ge_atTop 1] with t ht ht'
  intro L
  have ht₁ : 1 ≤ (t:ℝ) := by exact_mod_cast ht'
  obtain ⟨hs,hd'⟩ := hb t ht₁
  let f := fun y => ⟪forecast Q (lift v (error v F L y).val),face v.system h z t 0⟫
  have hx : Summable f := (hs.mul_left C).of_norm_bounded fun y => by
    rw [Real.norm_eq_abs]; exact ht L y
  have hm := (scan h v z t ((forecast Q).comp (lift v)) _ (regular_error v F L) hx).abs
  have hu : |∑' y, f y| < (C*B+1)*(t:ℝ)^(3-2*d-η) := by
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hx.norm).trans_lt ?_
    refine (hx.norm.tsum_le_tsum (fun y => ?_) (hs.mul_left C)).trans_lt ?_
    · rw [Real.norm_eq_abs]; exact ht L y
    rw [tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left hd' hC).trans_lt ?_
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right (lt_add_one _) (Real.rpow_pos_of_pos
      (zero_lt_one.trans_le ht₁) _)
  exact (hm.eventually (gt_mem_nhds hu)).mono fun _ hM => hM.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
