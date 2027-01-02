module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Response.Bound
import Mathlib.Tactic.Ring

/-! Any sequence of finite domains exhausting the lattice gives norm convergence on a fixed support. Consequently each fixed signed graph measure has a vanishing response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Response

open Network Network.Flow Finset MeasureTheory Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Acceleration.Start.Transfer (amount)
open Acceleration.Start.Local (region region_measurable)
open Network.Volume (Space)
open Route.Trace (enlarge measurable_enlarge)
open scoped Classical Topology

variable {κ : Type} {G : Frame κ}
    {a : Wide} {r u c L K : ℝ} {X V : Finset Site} {n : ℕ}
    {f : Flow.Family → Space → ℝ}
set_option maxHeartbeats 650000

theorem radius_tends (hr : 0 < r) :
    Tendsto (fun n : ℕ => r*n/2) atTop atTop := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (half_pos hr)
  exact ht.congr' (Eventually.of_forall fun n => by ring)

theorem tail_tends (hr : 0 < r) (K : ℝ) :
    Tendsto (fun n : ℕ => K * Far.mass * ((r*n/2)⁻¹)^3) atTop (𝓝 0) := by
  simpa only [zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero] using!
    ((radius_tends hr).inv_tendsto_atTop.pow 3).const_mul (K * Far.mass)

variable {W : ℕ → Finset Site}
    (hx : ∀ n, X ⊆ W n) (hw : Tendsto W atTop atTop)
    (q : ∀ n, Table.Map (Fiber G u r (W n)))

def restrict (i : ℕ) : Table.Map (Fiber G u r X) :=
  N.pre (enlarge (hx i)) (measurable_enlarge (hx i)) (q i)

include hw in
theorem strong (hK : 0 ≤ K) (hc : 0 < c) (hr : 0 < r) (hf : Majorant G u r X a c L K f)
    (he : ∀ᶠ i in atTop, ∀ w : Fiber G u r X,
      Slot.price G a.val w.val * q i (enlarge (hx i) w) =
        Acceleration.Start.Transfer.amount c w.val * (-(∫ z in (region r (W i))ᶜ, f w.val z))) :
    Tendsto (restrict hx q) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n,hn,hl,hε'⟩ := ((eventually_ge_atTop 1).and
    (((radius_tends hr).eventually_ge_atTop L).and
      ((tail_tends hr K).eventually (gt_mem_nhds hε)))).exists
  filter_upwards [he,hw.eventually_ge_atTop (box n)] with i hi hW
  rw [dist_zero_right]
  exact (norm_bound hK hc hr hf hn hl hW (hx i) (q i) hi).trans_lt hε'

theorem weak (h : Tendsto (restrict hx q) atTop (𝓝 0)) (μ : N (Fiber G u r X)) :
    Tendsto (fun i => N.eval _ μ (restrict hx q i)) atTop (𝓝 0) := by
  simpa only [Function.comp_apply,map_zero] using! ((N.eval _ μ).continuous.tendsto _).comp h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Response
end
