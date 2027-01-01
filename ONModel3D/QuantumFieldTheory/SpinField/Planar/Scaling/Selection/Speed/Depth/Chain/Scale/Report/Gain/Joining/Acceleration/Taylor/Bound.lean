module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor.Block
import Mathlib.Tactic.Positivity

/-! One double sum bounds all normalized coefficient blocks
at once. No inverse radius is charged per active site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor

open Filter
open scoped Topology

open scoped NNReal ENNReal
open Finset Function

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {p : FormalMultilinearSeries ℝ ℝ E} {r s : ℝ≥0} {C t : ℝ}
set_option maxHeartbeats 600000


theorem block_bound (hr : (r:ℝ≥0∞) + s < p.radius) :
    ∃ C ≥ (0:ℝ), ∀ k j, ‖block p r k j‖ * (s:ℝ)^j ≤ C := by
  let B (n : ℕ) := ∑' i : Σ l : ℕ, {a : Finset (Fin (n+l)) // a.card = l},
    ‖p (n+i.1)‖₊ * r ^ i.1 * s ^ n
  obtain ⟨h,hh⟩ := NNReal.summable_sigma.mp (p.changeOriginSeries_summable_aux₁ hr)
  refine ⟨((∑' n, B n:ℝ≥0):ℝ),NNReal.coe_nonneg _,fun k j => ?_⟩
  have hb : B j ≤ ∑' n, B n := hh.le_tsum j (fun _ _ => bot_le)
  have he : ‖block p r k j‖₊ * s ^ j ≤ B j := by
    refine le_trans ?_ (NNReal.tsum_comp_le_tsum_of_inj (h j) (i := Sigma.mk k) ?_)
    swap
    · intro a b hab
      exact eq_of_heq (Sigma.mk.inj hab).2
    change _ ≤ ∑' _ : {a : Finset (Fin (j+k)) // a.card = k}, ‖p (j+k)‖₊ * r^k * s^j
    rw [NNReal.tsum_mul_right]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simpa only [block,show ‖(r:ℝ)‖₊ = r from Real.nnNorm_of_nonneg (NNReal.coe_nonneg r)] using p.nnNorm_changeOriginSeries_apply_le_tsum j k (r:ℝ)
  simpa only [NNReal.coe_mul,NNReal.coe_pow,coe_nnNorm] using
    NNReal.coe_le_coe.mpr (he.trans hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor
end
