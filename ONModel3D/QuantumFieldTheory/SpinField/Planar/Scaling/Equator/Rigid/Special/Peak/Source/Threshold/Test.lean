module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Threshold.Spatial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A centered kernel divided by its spatial cost is a physical test
at the ambient unit, however narrow its fixed support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed.Threshold

open Real Set Metric
open Motion
open Final.Raw (Tile Patch)
open QFTInfra.Foundation (Point radius)
open Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion (Frame cut cut_one cut_mem cut_smooth cut_compact cut_zero)
open Final.Moment (Test Shape Range Weight Minor Suitable readWeighted)
open scoped Topology

variable {t s u h K A B n ε C b R : ℝ} {x y z q : Point 2}
    {F : Frame} {w : Window}

variable {d : ℝ}

def cost (C B d : ℝ) := 2*C+C*d⁻¹*B

theorem cost_pos (hc : 0 < C) (hu : 0 < B) (hd : 0 < d) :
    0 < cost C B d := by unfold cost; positivity

def test (C B d : ℝ) (q x : Point 2) (y : Point 2) :=
  Motion.localKernel q (d⁻¹ • (y-x)) / cost C B d

theorem test_bound (hc : 1 ≤ C) (hm : Modulus C) (hq : ‖q‖ ≤ 1/100)
    (hu : 0 < B) (hd : 0 < d) (hs : 12*d ≤ B) (x : Point 2) :
    Test B (B⁻¹ • x) (test C B d q x) := by
  have hp := zero_lt_one.trans_le hc
  have hk := cost_pos hp hu hd
  have hl : 2*C ≤ cost C B d := le_add_of_nonneg_right (by positivity)
  let g (y : Point 2) := d⁻¹ • (y-x)
  have hb (y) : |Motion.localKernel q (g y)| ≤ C := (hm q hq _).1
  refine ⟨?_,fun y => ?_,fun y z => ?_⟩
  · intro y hy
    rw [mem_closedBall,smul_inv_smul₀ hu.ne',dist_eq_norm]
    by_contra! he
    have hm' : 12 ≤ ‖d⁻¹ • (y-x)‖ := by
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le,le_inv_mul_iff₀ hd,mul_comm]
      exact hs.trans he.le
    exact hy (by rw [test,localKernel_large _ hm',zero_div])
  · rw [test,abs_div,abs_of_pos hk,div_le_iff₀ hk,one_mul]
    exact (hb y).trans (by linarith only [hl,hp])
  rw [test,test,← sub_div,abs_div,abs_of_pos hk,div_le_iff₀ hk,mul_comm _ (cost ..)]
  change |Motion.localKernel q (g y)-Motion.localKernel q (g z)| ≤ _
  rcases le_total 1 (dist y z/B) with hv|hv
  · refine le_trans ?_ (le_mul_of_one_le_right hk.le (one_le_rpow hv (by norm_num)))
    linarith only [abs_sub (Motion.localKernel q (g y)) (Motion.localKernel q (g z)),hb y,hb z,hl]
  have hn := div_nonneg (dist_nonneg (x := y) (y := z)) hu.le
  have he : dist (g y) (g z) = d⁻¹*dist y z := by
    rw [dist_eq_norm,dist_eq_norm]
    unfold g
    rw [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le]
  have hh := (hm q hq (g y)).2 (g z)
  rw [he] at hh
  exact hh.trans ((le_of_eq (by field_simp : C*(d⁻¹*dist y z) = C*d⁻¹*B*(dist y z/B))).trans
    (mul_le_mul (le_add_of_nonneg_left (by positivity))
      (self_le_rpow_of_le_one hn hv (by norm_num)) hn hk.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed.Threshold
end
