module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Recenter
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Take the coefficient of a specified power of the center
before applying any insertion. The remaining index is the
order in the short physical displacement. -/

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


def block (p : FormalMultilinearSeries ℝ ℝ E) (r : ℝ≥0) (k : ℕ) :
    FormalMultilinearSeries ℝ ℝ E :=
  fun j => p.changeOriginSeries j k (fun _ => (r:ℝ))

theorem block_sum [CompleteSpace E] (hr : 0 < (r:ℝ))
    (ht : (‖t‖₊:ℝ≥0∞) < p.radius) (j : ℕ) :
    HasSum (fun k => ((2/(r:ℝ)*t)/2)^k • (block p r k).coeff j)
      ((p.changeOrigin t).coeff j) := by
  have hm := p.hasFPowerSeriesOnBall_changeOrigin j (bot_le.trans_lt ht)
  have he := hm.hasSum (mem_eball_zero_iff.mpr ht)
  rw [zero_add] at he
  refine (ContinuousMultilinearMap.hasSum_eval he 1).congr_fun fun k => ?_
  let c := 2/(r:ℝ)*t/2
  have hd : t = c*(r:ℝ) := by unfold c; field_simp
  have hs := (p.changeOriginSeries j k).map_smul_univ (fun _ => c) (fun _ => (r:ℝ))
  simpa only [smul_eq_mul,← hd,prod_const,card_univ,Fintype.card_fin,block,
    FormalMultilinearSeries.coeff,_root_.smul_apply] using
      congrArg (fun A : ℝ [×j]→L[ℝ] E => A 1) hs.symm

theorem geometric (hs : 0 < (s:ℝ)) (hC : 0 ≤ C) {M : ℝ}
    (hm : C ≤ M) (h : (s:ℝ)⁻¹ ≤ M) {j : ℕ} {x : ℝ}
    (hx : x*(s:ℝ)^j ≤ C) : x ≤ M^(j+1) := by
  refine ((le_div_iff₀ (pow_pos hs j)).mpr hx).trans ?_
  rw [div_eq_mul_inv,← inv_pow,pow_succ']
  exact mul_le_mul hm (pow_le_pow_left₀ (inv_pos.mpr hs).le h j) (by positivity) (hC.trans hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor
end
