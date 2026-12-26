module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch.Definition
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Common zeros approaching the unperturbed root determine the
whole local graph. An affine graph can then be followed across the
complement of the zeros of its denominator. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch

open Filter Metric
open scoped Topology

theorem Meets.graph {F G : Family} {z : ℂ} {r : ℝ} {s : ℂ → ℂ}
    (h : Meets F G z) (hg : Entire G) (hf : F (z,0) = 0) (hr : 0 < r)
    (hs : Graph F z r 1 s) : ∀ w ∈ ball z r, G (w,s w) = 0 := by
  obtain ⟨w,u,hw,hu,he⟩ := h
  have hz := (hs.2 z (mem_ball_self hr)).2.2 0 (by simp) hf
  have hp : ∀ᶠ n in atTop, u n = s (w n) := by
    filter_upwards [hw.eventually (ball_mem_nhds z hr),
      Metric.tendsto_nhds.mp hu 1 zero_lt_one] with n hn hm
    rw [dist_zero_right] at hm
    exact (hs.2 _ hn).2.2 _ hm.le (he n).2.1
  have ht : Tendsto w atTop (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hw, hp.mono fun n hn => ?_⟩
    change w n ≠ z
    intro e
    exact (he n).1 (hn.trans ((congrArg s e).trans hz.symm))
  have hzero : ∃ᶠ x in 𝓝[≠] z, G (x,s x) = 0 :=
    ht.frequently (hp.mono fun n hn => by rw [← hn]; exact (he n).2.2).frequently
  have ha := (hg.curve isOpen_ball differentiableOn_id hs.1).analyticOnNhd isOpen_ball
  exact fun _ hx => ha.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_ball (mem_ball_self hr) hzero hx

private theorem nonzero_domain {g : ℂ → ℂ} {z : ℂ} (hg : Differentiable ℂ g) (hz : g z ≠ 0) :
    IsOpen {w | g w ≠ 0} ∧ IsPreconnected {w | g w ≠ 0} := by
  have ha := hg.differentiableOn.analyticOnNhd isOpen_univ
  have hm : {w | g w ≠ 0} ∈ codiscrete ℂ :=
    (ha.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ).resolve_left
      (fun he => hz (he (Set.mem_univ z)))
  obtain ⟨ho,hd⟩ := mem_codiscrete'.mp hm
  have hc := (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hd
  have hr : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  refine ⟨ho, ?_⟩
  rw [← compl_compl {w | g w ≠ 0}]
  exact (hc.isPathConnected_compl_of_one_lt_rank hr).isConnected.isPreconnected

theorem continue_graph {H : Family} {z : ℂ} {f g : ℂ → ℂ}
    (hh : Entire H) (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hz : g z ≠ 0)
    (hn : ∀ᶠ w in 𝓝 z, H (w,-f w / g w) = 0) :
    ∀ w, g w ≠ 0 → H (w,-f w / g w) = 0 := by
  obtain ⟨ho,hc⟩ := nonzero_domain hg hz
  have hd : DifferentiableOn ℂ (fun w => -f w / g w) {w | g w ≠ 0} :=
    hf.neg.differentiableOn.div hg.differentiableOn (fun _ hw => hw)
  have ha := (hh.curve ho differentiableOn_id hd).analyticOnNhd ho
  exact fun _ hw => ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc
    (show z ∈ {w | g w ≠ 0} from hz) hn hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch
