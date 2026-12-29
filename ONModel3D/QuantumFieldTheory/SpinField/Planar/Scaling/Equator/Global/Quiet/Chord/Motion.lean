module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Profile
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! The normalized sweep is continuous in the first radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open Set Real
open Loop.Probe.Tip.Chart
open Filter
open scoped Topology

variable {p x t : ℝ} {j : End}

theorem measurable_profile (p t : ℝ) : Measurable (profile p t) := by
  have hl (r u : ℝ) : Continuous (pin r u) := by
    unfold pin lift
    fun_prop
  exact Measurable.ite measurableSet_Iic (hl t 0).measurable
    ((((hl (other p t) (tilt p)).comp (continuous_id.sub continuous_const)).sub
      continuous_const).measurable)

private theorem continuous_pin {R : ℝ → ℝ} {I : Set ℝ}
    (hc : ContinuousOn R I) (hn : ∀ t ∈ I, R t ≠ 0) (u x : ℝ) :
    ContinuousOn (fun t => pin (R t) u x) I := by
  have h : ContinuousOn (fun t => (x + R t * sin u) / R t) I :=
    (continuousOn_const.add (hc.mul continuousOn_const)).div hc hn
  exact (hc.mul (continuousOn_const.sub (h.pow 2)).sqrt).sub (hc.mul continuousOn_const)

theorem continuous_profile (hp : Small p) (j : End) (x : ℝ) :
    ContinuousOn (fun t => profile p t x) (range p j) := by
  have hf : ContinuousOn (fun t => front t x) (range p j) :=
    continuous_pin continuousOn_id (fun _ ht => (hp.positive ht).ne') 0 x
  have hr : ContinuousOn (other p) (range p j) :=
    continuousOn_const.mul (continuousOn_const.add
      (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        (fun _ ht => hp.away ht)))
  have hg : ContinuousOn (fun t => back p t x) (range p j) :=
    (continuous_pin hr (fun _ ht => back_ne hp ht) (tilt p) (x-2*p)).sub continuousOn_const
  intro t ht
  have hm : Tendsto (meet p) (𝓝[range p j] t) (𝓝 (meet p t)) := meet_continuous hp j t ht
  rcases lt_trichotomy x (meet p t) with hx|hx|hx
  · rw [ContinuousWithinAt,profile_front hx.le]
    refine Tendsto.congr' ?_ (hf t ht)
    filter_upwards [hm.eventually (lt_mem_nhds hx)] with u hu
    exact (profile_front (show x < meet p u from hu).le).symm
  · subst x
    rw [ContinuousWithinAt,profile_front le_rfl]
    rw [tendsto_def]
    intro U hU
    have hU' : U ∈ 𝓝 (back p t (meet p t)) := by rwa [← contact hp ht]
    filter_upwards [(hf t ht) hU,(hg t ht) hU'] with u hu hv
    change profile p u (meet p t) ∈ U
    unfold profile
    split
    · exact hu
    exact hv
  rw [ContinuousWithinAt,profile_back hp ht hx.le]
  refine Tendsto.congr' ?_ (hg t ht)
  filter_upwards [hm.eventually (gt_mem_nhds hx)] with u hu
  rw [profile,ite_eq_right (show ¬x ≤ meet p u from not_le.mpr hu)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
