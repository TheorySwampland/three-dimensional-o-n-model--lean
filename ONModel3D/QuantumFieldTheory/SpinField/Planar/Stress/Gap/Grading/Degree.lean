module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Heat
import Mathlib.Tactic.Linarith

/-!
# Upper bound on a primary energy from the real heat step

The logarithmic derivative of the weighted square is increasing by
positivity, and is bounded above by 2d/r from the unweighted square.
Passing to large r forces the weighted square to decrease. The degree
bound follows by testing at arbitrarily small r.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading

namespace Action.Heat

open Filter
open scoped Topology

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
    {A : Action W} {H : ℝ → Form W} {L : Module.End ℝ W}
    {d p r : ℝ} {x y : W}

theorem slope_mono (h : A.Heat H L) (hp : A.Primary d x) (hx : x ≠ 0) :
    MonotoneOn (slope H L x) (Set.Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi _) ?_ ?_ ?_
  · exact fun r hr => (h.derivative_slope hr hp hx).continuousAt.continuousWithinAt
  · exact fun r hr => (h.derivative_slope (interior_subset hr) hp hx).differentiableAt.differentiableWithinAt
  · intro r hr
    have hr' : 0 < r := interior_subset hr
    rw [(h.derivative_slope hr' hp hx).deriv]
    exact div_nonneg (sub_nonneg.mpr ((h.positive r hr').cauchy (L x) x)) (sq_nonneg _)

theorem slope_le (h : A.Heat H L) (hr : 0 < r) (hp : A.Primary d x) (hx : x ≠ 0) :
    slope H L x r ≤ 2*d/r := by
  have hd := (h.monotone x).derivWithin_nonpos (x := r)
  rw [derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hr),
    (h.derivative_pair hr hp hp).deriv] at hd
  exact (div_le_iff₀ ((h.positive r hr).pos x hx)).mpr (sub_nonpos.mp hd)

theorem slope_nonpos (h : A.Heat H L) (hr : 0 < r) (hp : A.Primary d x) (hx : x ≠ 0) :
    slope H L x r ≤ 0 := by
  have hlim : Tendsto (fun s : ℝ => 2*d/s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
  filter_upwards [eventually_ge_atTop r] with s hs
  exact (h.slope_mono hp hx hr (hr.trans_le hs) hs).trans (h.slope_le (hr.trans_le hs) hp hx)

theorem weight_anti (h : A.Heat H L) (hp : A.Primary d x) (hx : x ≠ 0) :
    AntitoneOn (fun r => r^(2*d) * H r x x) (Set.Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi _) ?_ ?_ ?_
  · exact fun r hr => (h.derivative_weight hr hp hp).continuousAt.continuousWithinAt
  · exact fun r hr => (h.derivative_weight (interior_subset hr) hp hp).differentiableAt.differentiableWithinAt
  · intro r hr
    have hr' : 0 < r := interior_subset hr
    rw [(h.derivative_weight hr' hp hp).deriv]
    have hs := (div_le_iff₀ ((h.positive r hr').pos x hx)).mp (h.slope_nonpos hr' hp hx)
    rw [zero_mul] at hs
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hr'.le _) hs

theorem degree_le (h : A.Heat H L) (hp : A.Primary d x) (hx : x ≠ 0)
    (hg : ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), H r x x ≤ C * r^(-2*p)) : d ≤ p := by
  by_contra! hdp
  obtain ⟨C,hC⟩ := hg
  have hpos : 0 < 2*d + -2*p := by linarith
  have ht : Tendsto (fun r : ℝ => C * r^(2*d + -2*p)) (𝓝[>] 0) (𝓝 0) := by
    have hv := (Real.continuousAt_rpow_const 0 _ (Or.inr hpos.le)).tendsto.const_mul C
    simp only [Real.zero_rpow hpos.ne',mul_zero] at hv
    exact hv.mono_left nhdsWithin_le_nhds
  refine ((h.positive 1 one_pos).pos x hx).not_ge (le_of_tendsto_of_tendsto
    tendsto_const_nhds ht ?_)
  filter_upwards [hC,self_mem_nhdsWithin,
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 from eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds one_pos))] with r hr hr0 hr1
  have hr' : 0 < r := hr0
  have hu := h.weight_anti hp hx hr0 (show (1 : ℝ) ∈ Set.Ioi 0 from one_pos) hr1.le
  simp only [Real.one_rpow,one_mul] at hu
  rw [Real.rpow_add hr',mul_left_comm]
  exact hu.trans (mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg hr'.le _))


end Action.Heat

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading
end
