module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip.Local
import Mathlib.Tactic

/-! Support estimates controlling both signed and unsigned tests by the same count. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip

open MeasureTheory ProbabilityTheory Filter Mesh
open scoped Topology

open Finset
variable {ι : Type} {m : ℕ} {Δ b K L A : ℝ}
variable {rev : Bool} {j : Fin m} {i : ι}
  {D M H : Sample m ι → ℝ} {W : Sample m ι}

theorem continuous_innovation (rev : Bool) (j : Fin m) (i : ι) :
    Continuous (fun W : Sample m ι => innovation rev j W i) := by
  cases rev
  · exact (continuous_apply i).comp (continuous_apply j)
  exact (continuous_apply i).comp (continuous_residual j)

theorem abs_innovation_le (rev : Bool) (j : Fin m) (W : Sample m ι) (i : ι) :
    |innovation rev j W i| ≤ 2 * maximum W i := by
  have h₀ := abs_X_le W i j.isLt.le
  have h₁ := abs_X_le W i (Nat.succ_le_of_lt j.isLt)
  cases rev
  · change |W j i| ≤ _
    have he : W j i = X W (j.val+1) i - X W j.val i := by
      rw [X_succ,Pi.add_apply,add_sub_cancel_left]
    rw [he,two_mul]
    exact (abs_sub _ _).trans (add_le_add h₁ h₀)
  change |X W j.val i - (j.val:ℝ)/(j.val+1:ℝ) * X W (j.val+1) i| ≤ _
  rw [two_mul]
  refine (abs_sub _ _).trans (add_le_add h₀ ?_)
  rw [abs_mul,abs_of_nonneg (show 0 ≤ (j.val:ℝ)/(j.val+1:ℝ) by positivity)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (by positivity)).mpr
    (le_add_of_nonneg_right zero_le_one))).trans h₁

variable [DecidableEq ι]

theorem Local.support (a : Local rev j i K L A D M H W) (hK : 0 < K) (hd : D W ≠ 0) :
    maximum W i < K ∧ 0 < D W ∧ |H W| ≤ M W := by
  obtain ⟨G,M',H',hs,h⟩ := a
  have he := h (column W i)
  rw [splice_column,χ_column] at he
  have hc : 0 < χ K W i := lt_of_le_of_ne (χ_nonneg _ _ _) fun hz =>
    hd (by rw [he.1,← hz,zero_mul])
  have hu := (χ_pos_iff hK W i).mp hc
  have hv : maximum (column W i) () < K := by rwa [max_column]
  refine ⟨hu,lt_of_le_of_ne ?_ (Ne.symm hd),?_⟩
  · rw [he.1]
    exact mul_nonneg hc.le (hs.posG _ hv)
  rw [(he.2 hd).1,(he.2 hd).2]
  exact hs.score _ hv

theorem Local.abs_score (a : Local rev j i K L A D M H W) (hK : 0 < K) :
    ‖|H W| * D W‖ ≤ M W * D W := by
  by_cases hz : D W = 0
  · simp [hz]
  obtain ⟨_,hd,hh⟩ := a.support hK hz
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) hd.le)]
  exact mul_le_mul_of_nonneg_right hh hd.le

theorem Local.abs_signed (a : Local rev j i K L A D M H W) (hK : 0 < K) :
    ‖H W * D W * innovation rev j W i‖ ≤ 2*K * (M W * D W) := by
  by_cases hz : D W = 0
  · simp [hz]
  obtain ⟨hu,hd,hh⟩ := a.support hK hz
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos hd,mul_comm (2*K)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hh hd.le)
    ((abs_innovation_le _ _ _ _).trans (mul_le_mul_of_nonneg_left hu.le two_pos.le))
    (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans hh) hd.le)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip
end
