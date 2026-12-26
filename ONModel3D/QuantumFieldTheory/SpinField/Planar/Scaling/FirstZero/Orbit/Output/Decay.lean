module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test.Taylor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Tail
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.Decay

/-! Use the small-dose estimate for both signs at a fixed remote
distance, with transfer accuracy smaller than the square of the dose.
The unmarked signal tends to zero in the iterated limit, so the
mixed response vanishes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output

open Collision Filter
open Collision.Signal (endpoint endpointAt price)
open Cloud (Stage)
open Collision.Projection (Proper lead)
open Collision.Probe (read)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ : ℝ} {q : Cycle} {k : ℕ} {s : ℝ}

variable {Γ : Ring.Gauge}

theorem unmarked_at (h : SelectedAt ν S z μ Γ q)
    (hd : Terminal.Degree (unitReading μ) (k+2))
    (hs : s ≠ 0) :
    Tendsto (fun p => endpointAt ν z Γ k s p.1 p.2 [] []) (limit q) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  rw [limit,eventually_curry_iff]
  filter_upwards [(eventually_ge_atTop (10:ℝ)).filter_mono q.far_le,
    Metric.tendsto_nhds.mp (empty_zero_at h hd hs) _ (half_pos hε)] with R hr he
  filter_upwards [Metric.tendsto_nhds.mp (empty_limit_at h.toSampleAt hr k s)
    _ (half_pos hε)] with a ha
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add ha he).trans_eq (add_halves _))

theorem decay_at (h : SelectedAt ν S z μ Γ q) (hb : Ring.BoxBound ν z Γ)
    (hd : Terminal.Degree (unitReading μ) (k+2))
    (hs : Proper k s) (W : Peak.Windows) :
    Tendsto (fun p => read W p.2.2 (Probe.apply W p.2.2 (endpointAt ν z Γ k s p.1 p.2)))
      (limit q) (𝓝 0) := by
  obtain ⟨Q,hQ,hc,h₁⟩ := Test.common h W
  obtain ⟨H,hH,hR⟩ := Test.remote h k
  let L := max 1 (max (Evolution.size (lead s)) (Evolution.size (Projection.tail s)))
  have hl : 0 < L := zero_lt_one.trans_le (le_max_left ..)
  obtain ⟨C,hC,ht⟩ := Test.taylor_at q.main (Q := Q) h.along W k hc h₁ hl hH
  let data := fun p : ℝ × Stage => endpointAt ν z Γ k s p.1 p.2
  refine Terminal.tail (z₁ := fun p => Probe.apply W p.2.2 (data p) [] [])
    (r₀ := fun p => read W p.2.2 (data p))
    (unmarked_at h hd hs.1.ne') (by positivity : 0 < C+1)
    (div_pos (by norm_num : (0:ℝ) < 1/16) Q.capacity.1) ?_
  intro ε hε
  obtain ⟨K,hK,hp⟩ := Test.response_at (W := W) h hb hQ hd hs hc h₁ hε hH
  refine ⟨K,hK,?_⟩
  intro t h₀ hsmall u hu'
  have hm := (le_div_iff₀' Q.capacity.1).mp hsmall
  have hsq : 0 < t^2 := sq_pos_of_ne_zero (abs_pos.mp h₀)
  rw [limit,eventually_curry_iff]
  filter_upwards [(eventually_ge_atTop (10:ℝ)).filter_mono q.far_le,hR] with R hr hfee
  filter_upwards [hp hr hfee hm u hu' (t^2) hsq,ht hr hfee hm] with a ha hh
  obtain ⟨F,hF,hf,hg',hi⟩ := ha
  have ht' := hh (lead s) (Projection.tail s)
    ((le_max_left ..).trans (le_max_right ..)) ((le_max_right ..).trans (le_max_right ..))
  exact ⟨F [] [],hF,price ht' hf hg' hi⟩

theorem unmarked (h : Selected ν S z μ Δ q)
    (hd : Terminal.Degree (unitReading μ) (k+2))
    (hs : s ≠ 0) :
    Tendsto (fun p => endpoint ν z Δ k s p.1 p.2 [] []) (limit q) (𝓝 0) := by
  simpa only [Signal.endpoint_power] using unmarked_at h.general hd hs

theorem decay (h : Selected ν S z μ Δ q)
    (hd : Terminal.Degree (unitReading μ) (k+2))
    (hs : Proper k s) (W : Peak.Windows) :
    Tendsto (fun p => read W p.2.2 (Probe.apply W p.2.2 (endpoint ν z Δ k s p.1 p.2)))
      (limit q) (𝓝 0) := by
  simpa only [Signal.endpoint_power] using
    decay_at h.general (Ring.box_bound h.toRegular) hd hs W

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output
