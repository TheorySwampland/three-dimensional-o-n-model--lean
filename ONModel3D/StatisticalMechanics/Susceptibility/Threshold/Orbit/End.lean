module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Profile
import Mathlib.Tactic.Choose

/-! Both ends of a single limiting orbit are quiet. For a fixed angular
table, the error in comparing two offsets is independent of their distance
by the transport estimate in `Delay`. Near the forward supremum or backward
infimum this controls an entire window. First choose a late table, then a
far offset and only then a sufficiently late original mesh. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit

open Filter Set TopologicalSpace
open QuantumFieldTheory.SpinField.Planar.Scaling.Equator
open scoped Topology

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] [MetrizableSpace Z]
  {Y : ℝ → X} {K : Set X} {z : X → Z} {M : ℕ → ℝ → ℝ} {T L w e t u : ℕ → ℝ} {D : ℝ}
  {P : ℕ → X} {Q : X}

/-- The state space itself need not be metrizable. The profile is used to
choose approximations, and compactness lifts them back to actual laws. -/
theorem end_centre (hc : Trajectory Y K) (hz : Continuous z) (hi : Function.Injective z)
    (hD : 0 < D) (hb : Quiet.Bounded M) (ht : Window.Transport M T w D)
    (hs : Tables M T L e) (htime : Tendsto t atTop atTop)
    (hu : Tendsto u atTop atTop ∨ Tendsto u atTop atBot)
    (hm : ∀ j, Tendsto (fun i => Y (t i + u j)) atTop (𝓝 (P j)))
    (hQ : Tendsto P atTop (𝓝 Q)) : Q ∈ Quiet.centres Y M T L := by
  let := metrizableSpaceMetric Z
  obtain ⟨B,hB⟩ := flat_offsets hD hb ht hs htime hu
  obtain ⟨ε,_,hε,hεt⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hchoose (a : ℕ) : ∃ k ≥ a, ∃ s ≥ (a : ℝ), ∃ q ∈ Icc (-B) B,
      T k + 2 * L k ≤ s ∧ dist (z (Y s)) (z Q) < ε a ∧
        ∀ v : ℝ, |v - s| ≤ L k → |M k v - q| < ε a := by
    obtain ⟨k,hk,q,hq,hf⟩ := ((eventually_ge_atTop a).and (hB _ (hε a))).exists
    have hq' := Metric.tendsto_nhds.mp ((hz.tendsto Q).comp hQ) _ (half_pos (hε a))
    obtain ⟨j,hj,hj'⟩ := (hf.and hq').exists
    have htime' := tendsto_atTop_add_const_right atTop (u j) htime
    have hlim := Metric.tendsto_nhds.mp ((hz.tendsto _).comp (hm j)) _ (half_pos (hε a))
    obtain ⟨i,hw,hs',hl,hd⟩ := (hj.and_eventually ((htime'.eventually_ge_atTop (a:ℝ)).and
      ((htime'.eventually_ge_atTop (T k + 2 * L k)).and hlim))).exists
    refine ⟨k,hk,t i + u j,hs',q,hq,hl,?_,hw⟩
    exact (dist_triangle _ (z (P j)) _).trans_lt ((add_lt_add hd hj').trans_eq (add_halves _))
  choose k hk s hs' q hq hl hy hw using hchoose
  have hk' : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have hs'' : Tendsto s atTop atTop := tendsto_atTop_mono hs' tendsto_natCast_atTop_atTop
  have hlim : Tendsto (z ∘ Y ∘ s) atTop (𝓝 (z Q)) := by
    refine Metric.tendsto_nhds.mpr fun r hr => ?_
    filter_upwards [hεt.eventually_lt_const hr] with i hi
    exact (hy i).trans hi
  obtain ⟨b,_,v,hv,ht'⟩ := isCompact_Icc.tendsto_subseq hq
  have hv' := hv.tendsto_atTop
  refine ⟨k ∘ v,s ∘ v,b,hk'.comp hv',hs''.comp hv',Eventually.of_forall
    (fun i => hl (v i)),?_,(hc.lift hz hi hs'' hlim).comp hv'⟩
  intro r hr
  filter_upwards [(hεt.comp hv').eventually_lt_const (half_pos hr),
    Metric.tendsto_nhds.mp ht' _ (half_pos hr)] with i he hd u hu
  rw [Real.dist_eq] at hd
  exact (abs_sub_le _ (q (v i)) _).trans_lt
    ((add_lt_add ((hw (v i) u hu).trans he) hd).trans_eq (add_halves r))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit
