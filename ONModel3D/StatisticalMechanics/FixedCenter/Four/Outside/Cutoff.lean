module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Outside.Definition
import Mathlib.Tactic

/-! A sufficient centered cutoff controls the actual central and leaf
moduli after the spin-dependent translation. Only the original spins
from the first sample enter the drift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Outside

open MeasureTheory Finset
open Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E : Type} {G : Graph N V E} {s L : ℝ}
  {e : E} {x y : Snapshot N V E}

theorem mean_le (G : Graph N V E) (σ : V → Spin N) (i : Center E) :
    ‖G.μ σ i‖ ≤ 2 * G.β := by
  rw [Graph.μ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos G.pos, mul_comm 2]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    ((add_le_add (Elevate.norm_A _ _ _ _) (Elevate.norm_A _ _ _ _)).trans_eq (by norm_num))) G.pos.le

theorem drift_le (G : Graph N V E) (q : Base N V E) (i : Branch E) :
    ‖G.drift q i‖ ≤ ‖q.2 (i.1.1,i.2)‖ := by
  rw [Graph.drift, norm_mul, Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (Elevate.norm_A _ _ _ _)

theorem Z_le (G : Graph N V E) (hs : 0 < s) (x : Snapshot N V E) (i : Branch E) :
    |‖G.Z x.1 s x.2 i‖ - 1| ≤ s * ‖x.1.2 (i.1.1,i.2)‖ + ‖point x.2 i‖ := by
  have h := abs_norm_sub_norm_le (G.Z x.1 s x.2 i) (1 : ℂ)
  rw [norm_one] at h
  refine h.trans ?_
  rw [Graph.Z, add_assoc, add_sub_cancel_left]
  refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  exact mul_le_mul_of_nonneg_left (drift_le _ _ _) hs.le

variable [DecidableEq E]

theorem center_le (hL : 8 * G.β ≤ L) (hy : Safe s L e y) (x : Snapshot N V E) (l : Bool) :
    ‖(draw G (refresh e x y)).1.2 (e,l)‖ ≤ L / 2 := by
  simp only [draw, Graph.start, Pi.add_apply, refresh, ite_true]
  exact (norm_add_le _ _).trans (by linarith only [hL, mean_le G x.1.1 (e,l), hy.1 l])

theorem good_refresh (hs : 0 < s) (hs' : s ≤ 1) (hL : 8 * G.β ≤ L)
    (hy : Safe s L e y) (x : Snapshot N V E) :
    Elevate.Good s L {e} (View.record G s (draw G (refresh e x y))) := by
  have h0 : 0 ≤ L := by linarith only [G.pos, hL]
  have h1 : s ≤ Real.sqrt s := by
    rw [← sq_le_sq₀ hs.le (Real.sqrt_nonneg _), Real.sq_sqrt hs.le, sq]
    exact mul_le_of_le_one_left hs.le hs'
  constructor
  · intro u hu l
    obtain rfl := mem_singleton.mp hu
    exact (center_le hL hy x l).trans (half_le_self h0)
  intro u hu o l
  obtain rfl := mem_singleton.mp hu
  refine (Z_le G hs (draw G (refresh u x y)) ((u,o),l)).trans ?_
  have hc := mul_le_mul h1 (center_le hL hy x l) (norm_nonneg _) (Real.sqrt_nonneg _)
  have hp : point (draw G (refresh u x y)).2 ((u,o),l) = point y.2 ((u,o),l) := by
    simp only [draw, refresh, point, ite_true]
  rw [hp]
  exact (add_le_add hc (hy.2 o l)).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Outside
end
