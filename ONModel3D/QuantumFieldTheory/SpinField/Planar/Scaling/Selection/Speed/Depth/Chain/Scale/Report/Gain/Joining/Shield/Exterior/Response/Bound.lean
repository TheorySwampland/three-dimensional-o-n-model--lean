module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Nest
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform control of all measured graphs in one finite support gives a norm bound for the restriction of the residual, with the actual lattice spacing. -/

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

def Majorant (G : Frame κ) (u r : ℝ) (X : Finset Site) (a : Wide) (c L K : ℝ)
    (f : Flow.Family → Space → ℝ) : Prop :=
  ∀ w : Fiber G u r X, ∀ z : Space, L ≤ ‖z‖ →
    Acceleration.Start.Transfer.amount c w.val * ‖f w.val z‖ ≤ K * Slot.price G a.val w.val * (‖z‖⁻¹)^6

variable (hK : 0 ≤ K) (hc : 0 < c) (hr : 0 < r) (hf : Majorant G u r X a c L K f)

include hK hc hr hf

theorem local_bound (hn : 1 ≤ n) (hl : L ≤ r*n/2) (hv : box n ⊆ V)
    (w : Fiber G u r X) (q : ℝ)
    (he : Slot.price G a.val w.val * q =
      Acceleration.Start.Transfer.amount c w.val * (-(∫ z in (region r V)ᶜ, f w.val z))) :
    ‖q‖ ≤ K * Far.mass * ((r*n/2)⁻¹)^3 := by
  have hp := Slot.price_pos G a.val w.val
  have ht : ∀ᵐ z ∂volume.restrict (region r V)ᶜ, ‖Acceleration.Start.Transfer.amount c w.val * f w.val z‖ ≤
      K * Slot.price G a.val w.val * (‖z‖⁻¹)^6 := by
    filter_upwards [ae_restrict_mem (region_measurable r V).compl] with z hz
    rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ Acceleration.Start.Transfer.amount c w.val from (pow_pos hc _).le)]
    exact hf w z (hl.trans (Far.beyond hr hn hv hz))
  have hb := Far.tail hr hn hv (mul_nonneg hK hp.le) ht
  rw [integral_const_mul] at hb
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = ‖Slot.price G a.val w.val * q‖ := by rw [norm_mul,Real.norm_of_nonneg hp.le]
    _ = ‖Acceleration.Start.Transfer.amount c w.val * ∫ z in (region r V)ᶜ, f w.val z‖ := by
      rw [he,mul_neg,norm_neg]
    _ ≤ _ := hb.trans_eq (by ring)

theorem norm_bound (hn : 1 ≤ n) (hl : L ≤ r*n/2) (hv : box n ⊆ V)
    (hv' : X ⊆ V) (q : Table.Map (Fiber G u r V))
    (he : ∀ w : Fiber G u r X, Slot.price G a.val w.val * q (enlarge hv' w) =
      Acceleration.Start.Transfer.amount c w.val * (-(∫ z in (region r V)ᶜ, f w.val z))) :
    ‖N.pre (enlarge hv') (measurable_enlarge hv') q‖ ≤
      K * Far.mass * ((r*n/2)⁻¹)^3 := by
  have hp := Far.mass_nonneg
  refine (Table.norm_le (by positivity)).mpr fun w => ?_
  rw [N.pre_apply]
  exact local_bound hK hc hr hf hn hl hv w _ (he w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Response
end
