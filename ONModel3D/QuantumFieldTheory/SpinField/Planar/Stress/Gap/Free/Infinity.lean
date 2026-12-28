module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Remote
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Uniform control at infinity and one clustering sequence

Compression to radius R+2 leaves the whole path outside the exceptional
ball. Every separation bound then cancels exactly against its magnetic
weight. On a fixed ray the cluster error tends to zero.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace


namespace Remote

variable {δ q : ℝ} {f : Space → ℝ}

theorem exterior (h : Remote δ f q) : Exterior f := by
  obtain ⟨c,hc,hd⟩ := separation h.injective
  obtain ⟨C,hC⟩ := h.annulus c hc
  let Z := ∑ i, ‖h.z i‖
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hR := h.radius
  refine ⟨C,(h.R+2)*(Z+1),fun t ht => ?_⟩
  have ht' : 0 < ‖t‖ := lt_of_lt_of_le (by positivity) ht
  let s := (h.R+2)/‖t‖
  have hs : 0 < s := div_pos (by positivity) ht'
  have hu : s ≤ 1 := (div_le_one ht').mpr (by nlinarith)
  have hn : ‖s • t‖ = h.R+2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    exact div_mul_cancel₀ _ ht'.ne'
  have hz (i : Fin h.m) : ‖s • h.z i‖ ≤ 1 := by
    have hi : ‖h.z i‖ ≤ Z := Finset.single_le_sum (f := fun j => ‖h.z j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    unfold s
    rw [div_mul_eq_mul_div,div_le_one ht']
    exact (mul_le_mul_of_nonneg_left (by linarith : ‖h.z i‖ ≤ Z+1) (by positivity)).trans ht
  have he (i : Fin h.m) : h.R+1 ≤ ‖moved h.z t s i‖ ∧ ‖moved h.z t s i‖ ≤ h.R+3 := by
    rw [moved,smul_add]
    have hl := norm_le_norm_sub_add (s • t) (-(s • h.z i))
    rw [sub_neg_eq_add,norm_neg,add_comm (s • t)] at hl
    constructor
    · linarith [hz i]
    exact (norm_add_le _ _).trans (by linarith [hz i])
  refine h.normalized_bound s hs hu t (fun i => by linarith [(he i).1])
    (hC s hs hu _ he ?_)
  intro i j hij
  simp only [moved,dist_eq_norm,← smul_sub,add_sub_add_right_eq_sub,norm_smul,
    Real.norm_eq_abs,abs_of_pos hs]
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hd i j hij) hs.le

theorem sequence (h : Remote δ f q) :
    ∃ u : ℕ → Space, Tendsto (fun n => ‖u n‖) atTop atTop ∧
      Tendsto (fun n => f (u n)) atTop (𝓝 q) := by
  obtain ⟨w,hw,C,hC⟩ := h.cluster
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hi := tendsto_inv_atTop_nhdsGT_zero.comp hn
  have hz := tendsto_inv_atTop_zero.comp hn
  refine ⟨fun n => (n:ℝ) • w,?_,?_⟩
  · simpa only [norm_smul,Real.norm_natCast] using hn.atTop_mul_const (h.radius.trans_lt hw)
  have he : ∀ᶠ n : ℕ in atTop, ∀ i, h.R < ‖w + (n:ℝ)⁻¹ • h.z i‖ := by
    refine eventually_all.mpr fun i => ?_
    have ht := (tendsto_const_nhds (x := w)).add
      (hz.smul (tendsto_const_nhds (x := h.z i)))
    rw [zero_smul,add_zero] at ht
    exact ht.norm.eventually_const_lt hw
  have hlim := hz.sqrt.const_mul C
  rw [Real.sqrt_zero,mul_zero] at hlim
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [he,hi.eventually hC,hn.eventually (eventually_gt_atTop 1)] with n hs hb h₁
  have hp := zero_lt_one.trans h₁
  have hi' : (n:ℝ)⁻¹ ≤ 1 := (inv_le_one_of_one_le₀ h₁.le)
  have hz' : moved h.z ((n:ℝ) • w) (n:ℝ)⁻¹ = fun i => w + (n:ℝ)⁻¹ • h.z i := by
    funext i
    rw [moved,smul_add,inv_smul_smul₀ hp.ne',add_comm]
  rw [Real.dist_eq,h.transfer _ (inv_pos.mpr hp) hi' (by rw [hz']; exact hs),hz']
  exact hb

end Remote

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
