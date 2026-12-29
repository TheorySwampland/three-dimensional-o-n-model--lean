module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Signal.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common power envelope for both shoulder errors.
At the remote endpoint the cutoff and the weight each contribute
at most one factor of sixty-four. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained.Signal

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.Loop UniqueCFT.Selection.WingMotion
open Time.Solo

variable {S : Finset Sweep.Site → ℝ} {M α p a β θ t : ℝ}

private theorem remote (hp : p ∈ Ioc (0:ℝ) (1/384)) (hb : β ∈ Ioc (0:ℝ) 1)
    (ht : θ ∈ Ioo (0:ℝ) (π/2)) :
    far β θ ≤ 4096 * β^(-p) * q p 1 θ := by
  have hn : 0 ≤ q p 1 θ :=
    le_min (rpow_nonneg (div_nonneg ht.1.le zero_le_one) _) zero_le_one
  by_cases h : β/64 ≤ θ
  · have hd : β/64 ∈ Ioc (0:ℝ) 1 := ⟨div_pos hb.1 (by norm_num), by linarith only [hb.2]⟩
    have hl := lower hp.1 hd h
    rw [div_rpow hb.1.le (by norm_num)] at hl
    have hc : (64:ℝ)^p ≤ 64 := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le
        (by norm_num : (1:ℝ) ≤ 64) (show p ≤ 1 by linarith only [hp.2])
    have hq : β^p ≤ q p 1 θ * 64 :=
      ((div_le_iff₀ (rpow_pos_of_pos (by norm_num : (0:ℝ) < 64) p)).mp hl).trans
        (mul_le_mul_of_nonneg_left hc hn)
    refine (le_abs_self _).trans ((far_bound hb ht).trans ?_)
    rw [rpow_neg hb.1.le,mul_comm 4096,inv_mul_eq_div,div_mul_eq_mul_div,le_div_iff₀
      (rpow_pos_of_pos hb.1 p)]
    linarith only [hq]
  rw [far,ite_eq_right h]
  exact mul_nonneg (mul_nonneg (by norm_num) (rpow_nonneg hb.1.le _)) hn

private theorem nearby (hp : p ∈ Ioc (0:ℝ) (1/384)) (hb : β ∈ Ioc (0:ℝ) 1)
    (ht : θ ∈ Ioo (0:ℝ) (π/2)) :
    near β θ ≤ β^(-p) * q p 1 θ := by
  have hn : 0 ≤ q p 1 θ :=
    le_min (rpow_nonneg (div_nonneg ht.1.le zero_le_one) _) zero_le_one
  refine le_trans ?_ (le_mul_of_one_le_left hn
    (one_le_rpow_of_pos_of_le_one_of_nonpos hb.1 hb.2 (neg_nonpos.mpr hp.1.le)))
  rw [near]
  split
  · rename_i h
    have hu : θ ≤ 1 := by linarith only [h,hb.2]
    rw [q,div_one,min_eq_left (rpow_le_one ht.1.le hu hp.1.le)]
    exact rpow_le_rpow_of_exponent_ge ht.1 hu (by linarith only [hp.2])
  exact hn

theorem charges (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (ha : 0 < α)
    (hy : Weighted α (straightLog S) t) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hb : β ∈ Ioc (0:ℝ) 1) :
    smooth α (signal S (far β)) t + smooth α (signal S (near β)) t ≤
      4097 * β^(-p) * smooth α (signal S (q p 1)) t := by
  have h₁ := compare hs hf ha hy hp (far_measurable measurable_const measurable_id)
    (fun _ h => far_bound hb h) (fun _ h => remote hp hb h)
  have h₂ := compare hs hf ha hy hp (near_measurable measurable_const measurable_id)
    (fun _ h => near_bound hb h) (fun _ h => nearby hp hb h)
  exact (add_le_add h₁.2 h₂.2).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained.Signal
end
