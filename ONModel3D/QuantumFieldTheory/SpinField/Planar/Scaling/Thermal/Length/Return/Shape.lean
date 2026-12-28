module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.General
import Mathlib.Tactic.FieldSimp

/-! Coarse powers at any two physical separations and the quadratic
envelope on every annulus. Neither price comparison requires a
further choice of return times. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Filter
open Reheat (profile)
open IntegerCharge.Growth.Price (Shape envelope)
open scoped Topology

variable {D : ℝ} {P : FieldLaw 2} {g : ℝ → ℝ}

theorem Bounds.coarse (h : Bounds g) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ x y : ℝ, 0 < x → x ≤ y →
      a * (y/x) * g y ≤ g x ∧ g x ≤ A * (y/x)^2 * g y := by
  obtain ⟨η,a,A,hη,ha,hA,hb⟩ := h.growth
  refine ⟨a,A,ha,hA,fun x y hx hxy => ?_⟩
  have hp := h.positive (hx.trans_le hxy)
  have hr := (one_le_div hx).mpr hxy
  have hl : y/x ≤ (y/x) ^ (1+η) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hr (show (1:ℝ) ≤ 1+η by linarith)
  have hu : (y/x)^(3/2:ℝ) ≤ (y/x)^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  exact ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl ha.le) hp.le).trans
    (hb x y hx hxy).1, (hb x y hx hxy).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hA.le) hp.le)⟩

theorem Bounds.distant (h : Bounds g) : Tendsto g atTop (𝓝 0) := by
  obtain ⟨a,_,ha,_,hb⟩ := h.coarse
  refine squeeze_zero' ?_ ?_ ((tendsto_id (α := ℝ)).const_div_atTop (g 1 / a))
  · exact (eventually_gt_atTop 0).mono fun _ hr => (h.positive hr).le
  filter_upwards [eventually_ge_atTop 1] with r hr
  have ht := (hb 1 r zero_lt_one hr).1
  rw [div_one] at ht
  change g r ≤ g 1 / a / r
  rw [div_div]
  exact (le_div_iff₀' (mul_pos ha (zero_lt_one.trans_le hr))).mpr ht

theorem Bounds.singular (h : Bounds g) : Tendsto g (𝓝[>] 0) atTop := by
  obtain ⟨a,_,ha,_,hb⟩ := h.coarse
  have hp := h.positive zero_lt_one
  refine tendsto_atTop.mpr fun B => ?_
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0)),
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_ge_atTop (B / (a*g 1))] with r hr hr' ht
  refine le_trans ?_ (hb r 1 hr hr'.le).1
  rw [one_div, mul_right_comm]
  exact (div_le_iff₀' (mul_pos ha hp)).mp ht

theorem Bounds.small (h : Bounds g) : Tendsto (fun t => t^2 * g t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_,_,A,_,_,hA,hb⟩ := h.growth
  have ht : Tendsto (fun t : ℝ => t^(1/2:ℝ) * (A*g 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const 0 (1/2:ℝ) (Or.inr (by norm_num))).tendsto
    simpa only [Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0),zero_mul] using
      ((hc.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).mul_const (A*g 1))
  refine squeeze_zero' ?_ ?_ ht
  · exact (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).mono
      fun t ht => mul_nonneg (sq_nonneg t) (h.positive ht).le
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with t ht ht'
  have hp : 0 < t := ht
  refine (mul_le_mul_of_nonneg_left (hb t 1 hp ht'.le).2 (sq_nonneg _)).trans_eq ?_
  have he : t^2 = t^(1/2:ℝ) * t^(3/2:ℝ) := by
    rw [← Real.rpow_add hp,show (1/2:ℝ) + 3/2 = 2 by norm_num,Real.rpow_two]
  rw [one_div,Real.inv_rpow hp.le,he]
  field_simp

theorem Bounds.shape (h : Bounds (profile P)) (ho : Origin D P) : Shape (profile P) :=
  ⟨h.positive,fun {_ _} => ho.antitone,ho.continuous_profile,h.small⟩

theorem Bounds.price (h : Bounds g) (hs : Shape g) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 256 ≤ C ∧ ∀ r : ℝ, 0 < r → envelope g r ≤ C * g (B*r) := by
  obtain ⟨_,A,_,hA,hb⟩ := h.coarse
  refine ⟨max 256 (A * max 1 (A * B^2)),le_max_left ..,fun r hr => ?_⟩
  have hp := h.positive (mul_pos hB hr)
  obtain ⟨t,ht,htr,he⟩ := hs.attain hr
  have hl : envelope g r ≤ A * g r := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
    rw [he]
    refine (mul_le_mul_of_nonneg_left (hb t r ht htr).2 (sq_nonneg _)).trans_eq ?_
    field_simp
  refine hl.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA.le
  rcases le_total B 1 with hle|hle
  · exact (hs.anti (mul_pos hB hr) (mul_le_of_le_one_left hr.le hle)).trans
      (le_mul_of_one_le_left hp.le (le_max_left ..))
  have hc := (hb r (B*r) hr (le_mul_of_one_le_left hr.le hle)).2
  rw [mul_div_cancel_right₀ _ hr.ne'] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
