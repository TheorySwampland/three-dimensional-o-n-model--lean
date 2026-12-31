module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Increment
public import Mathlib.Topology.Instances.RealVectorSpace
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The scaled logarithmic increment is locally equicontinuous
on the physical sequence. Its limiting additive function is
therefore linear. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference

open Filter MeasureTheory Real Set
open Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile (bump smooth smooth_deriv codim)
open Source.Insertion (drift codim_hasDerivAt)
open scoped Topology

def speed (F : Frame) (a s : ℝ) := Source.Insertion.drift F.ν (F.t+s) / a

theorem increment_deriv {F : Frame} (hν : IsFreeBoundaryState betaChi F.ν) (a s : ℝ) :
    HasDerivAt (increment F a) (speed F a s) s := by
  have hd := (codim_hasDerivAt hν (F.t+s)).comp s ((hasDerivAt_id' s).const_add F.t)
  rw [mul_one] at hd
  exact (hd.sub_const _).div_const _

theorem speed_deriv {F : Frame} (hν : IsFreeBoundaryState betaChi F.ν) (a s : ℝ) :
    HasDerivAt (speed F a) (curvature F s / a) s := by
  have hj := test_bump.derivative.derivative
  have hd := (smooth_deriv hν hj.regular hj.compact (F.t+s)).comp s
    ((hasDerivAt_id' s).const_add F.t)
  rw [mul_one] at hd
  exact (hd.div_const 2).div_const a

variable {u : Ultrafilter ℕ} {F : ℕ → Frame} {L a : ℕ → ℝ} {φ : ℝ → ℝ}
    (hw : Ward u F L a) (hb : TraceBound u F L a) (ha : ∀ᶠ i in u, 0 < a i)
    (hν : ∀ᶠ i in u, IsFreeBoundaryState betaChi (F i).ν)
    (ho : Observed u F L a φ)

include hw hb ha hν

theorem equicontinuous {B : ℝ} (hB : 0 < B) :
    ∃ C > (0:ℝ), ∀ᶠ i in u, ∀ s t, |s| ≤ B → |t| ≤ B →
      dist (increment (F i) (a i) t) (increment (F i) (a i) s) ≤ C * dist t s ∧
      dist (speed (F i) (a i) t) (speed (F i) (a i) s) ≤ C * dist t s := by
  obtain ⟨C,hC,hc⟩ := drift_bound hw hb ha hB
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,ha,hν] with i hi hai hνi s t hs ht
  have bound {y : ℝ} (hy : |y| ≤ C * a i) : ‖y / a i‖ ≤ C := by
    rwa [Real.norm_eq_abs, abs_div, abs_of_pos hai, div_le_iff₀ hai]
  simp only [dist_eq_norm]
  exact ⟨(convex_Icc (-B) B).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (increment_deriv hνi (a i) x).hasDerivWithinAt)
    (fun x hx => bound (hi x (abs_le.mpr hx)).1) (abs_le.mp hs) (abs_le.mp ht),
    (convex_Icc (-B) B).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (speed_deriv hνi (a i) x).hasDerivWithinAt)
    (fun x hx => bound (hi x (abs_le.mpr hx)).2) (abs_le.mp hs) (abs_le.mp ht)⟩

include ho

theorem moving_increment {x : ℕ → ℝ} {s : ℝ} (hx : Tendsto x u (𝓝 s)) :
    Tendsto (fun i => increment (F i) (a i) (x i)) u (𝓝 (shiftValue φ s)) := by
  obtain ⟨C,_,hc⟩ := equicontinuous hw hb ha hν (show 0 < |s|+1 by positivity)
  have hd := (hx.dist (tendsto_const_nhds (x := s))).const_mul C
  rw [dist_self, mul_zero] at hd
  refine (increment_limit hw ha ho s).1.congr_dist ?_
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hd
  filter_upwards [hc, hx.abs.eventually_le_const (lt_add_one _)] with i hi hxi
  rw [dist_comm]
  exact (hi s (x i) (lt_add_one _).le hxi).1

theorem linear (hu : (u : Filter ℕ) ≤ atTop) (s : ℝ) :
    shiftValue φ s = s * shiftValue φ 1 := by
  have hv : Lattice.Varying u univ (fun i => increment (F i) (a i)) (shiftValue φ) :=
    fun _ _ _ hx => moving_increment hw hb ha hν ho (hx.mono_right nhdsWithin_le_nhds)
  let D : ℝ →+ ℝ :=
    { toFun := shiftValue φ
      map_zero' := by
        have h := increment_add hw ha ho 0 0
        rw [add_zero] at h
        linarith only [h]
      map_add' := increment_add hw ha ho }
  have hc : Continuous D := continuousOn_univ.mp (hv.continuous hu)
  simpa only [smul_eq_mul, mul_one] using! map_real_smul D hc s 1

theorem moving_speed (hu : (u : Filter ℕ) ≤ atTop)
    {x : ℕ → ℝ} {s : ℝ} (hx : Tendsto x u (𝓝 s)) :
    Tendsto (fun i => speed (F i) (a i) (x i)) u (𝓝 (shiftValue φ 1)) := by
  obtain ⟨C,hC,hc⟩ := equicontinuous hw hb ha hν (show 0 < |s|+2 by positivity)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let h := min 1 (ε/2/C)
  have hh : 0 < h := by unfold h; positivity
  have hd : C*h ≤ ε/2 := by
    rw [mul_comm, ← le_div_iff₀ hC]
    exact min_le_right ..
  have ht := ((moving_increment hw hb ha hν ho (hx.add_const h)).sub
    (moving_increment hw hb ha hν ho hx)).div_const h
  have heq : (shiftValue φ (s+h) - shiftValue φ s) / h = shiftValue φ 1 := by
    rw [linear hw hb ha hν ho hu (s+h), linear hw hb ha hν ho hu s, add_mul,
      add_sub_cancel_left, mul_div_cancel_left₀ _ hh.ne']
  rw [heq] at ht
  filter_upwards [hc, hν, hx.abs.eventually_le_const (lt_add_one _),
    Metric.tendsto_nhds.mp ht _ (half_pos he)] with i hi hνi hxi hi'
  let f := increment (F i) (a i)
  let g := speed (F i) (a i)
  have hfg (y : ℝ) : HasDerivAt f (g y) y := increment_deriv hνi (a i) y
  obtain ⟨y, hy, hy'⟩ := exists_hasDerivAt_eq_slope f g (lt_add_of_pos_right (x i) hh)
    (continuous_iff_continuousAt.mpr fun y => (hfg y).continuousAt).continuousOn
    (fun y _ => hfg y)
  rw [add_sub_cancel_left] at hy'
  have hx' : |y| ≤ |s|+2 := by
    have h₀ : h ≤ 1 := min_le_left ..
    rw [abs_le]
    constructor <;> linarith only [hy.1, hy.2, h₀, (abs_le.mp hxi).1, (abs_le.mp hxi).2]
  have hsmall : dist (x i) y ≤ h := by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith only [hy.1,hy.2,hh]
  have h₁ := (hi y (x i) hx' (by linarith only [hxi])).2.trans
    ((mul_le_mul_of_nonneg_left hsmall hC.le).trans hd)
  have h₂ : dist (g y) (shiftValue φ 1) < ε/2 := by rw [hy']; exact hi'
  exact ((dist_triangle _ _ _).trans_lt (add_lt_add_of_le_of_lt h₁ h₂)).trans_eq (add_halves ε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference
end
