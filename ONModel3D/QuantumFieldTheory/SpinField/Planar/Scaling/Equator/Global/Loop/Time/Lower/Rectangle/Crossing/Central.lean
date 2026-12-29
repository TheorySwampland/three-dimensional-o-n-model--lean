module

public import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Ring

/-! A symmetric pair of points near the center of a holomorphic disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing

open Set Metric

theorem central_lipschitz {f : ℂ → ℂ} {u d B a : ℝ}
    (hd : 0 < d) (_hB : 0 ≤ B)
    (_hc : ContinuousOn f (closedBall ((u : ℂ) * Complex.I) d))
    (hf : DifferentiableOn ℂ f (ball ((u : ℂ) * Complex.I) d))
    (hb : ∀ z ∈ closedBall ((u : ℂ) * Complex.I) d, ‖f z‖ ≤ B)
    (ha : 0 ≤ a) (had : a < d) :
    ‖f ((a : ℂ) + (u : ℂ) * Complex.I) - f (-(a : ℂ) + (u : ℂ) * Complex.I)‖ ≤ (4*B/d)*a := by
  let c := (u : ℂ) * Complex.I
  have hmap : MapsTo f (ball c d) (closedBall (f c) (2*B)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hb z (ball_subset_closedBall hz))
      (hb c (mem_closedBall_self hd.le)))
  have hp : dist ((a : ℂ) + c) c = a := by
    rw [dist_eq_norm,add_sub_cancel_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  have hm : dist (-(a : ℂ) + c) c = a := by
    rw [dist_eq_norm,add_sub_cancel_right,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  have hplus := Complex.dist_le_div_mul_dist_of_mapsTo_ball hf hmap
    (mem_ball.mpr (hp.trans_lt had))
  have hminus := Complex.dist_le_div_mul_dist_of_mapsTo_ball hf hmap
    (mem_ball.mpr (hm.trans_lt had))
  rw [hp] at hplus
  rw [hm] at hminus
  change ‖f ((a : ℂ)+c) - f (-(a : ℂ)+c)‖ ≤ _
  rw [← dist_eq_norm]
  calc
    _ ≤ dist (f ((a : ℂ)+c)) (f c) + dist (f c) (f (-(a : ℂ)+c)) := dist_triangle _ _ _
    _ ≤ (2*B/d)*a + (2*B/d)*a := add_le_add hplus ((dist_comm _ _).trans_le hminus)
    _ = (4*B/d)*a := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing
end
