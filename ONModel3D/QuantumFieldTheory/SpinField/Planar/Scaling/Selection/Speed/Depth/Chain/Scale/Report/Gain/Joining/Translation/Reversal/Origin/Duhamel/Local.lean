module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Signal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Test the residual of a large box on a smaller set of occupied sites. The mark is ignored only after the earlier inverse operations have finished. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel

open Network Network.Flow Network.Flow.Room Finset MeasureTheory Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Carrier Fiber unit)
open Acceleration.Start
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Network.Volume (Space)
open Joining.Translation.Reversal.Origin (onChart)
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {η a θ : Wide} {r u c b : ℝ} {X : Finset Site}
    {E : Set (Flow.Family × Space)}
    {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c η o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {S : F.Solvable ι T d o W}
    {v : ℝ → Fin d → ℝ}

local notation "V₀" => Acceleration.Start.Contact.raw F o η x

variable {K M : ℝ} {hK : 0 ≤ K} {hc : 1 ≤ c} {C : Rates}
    (A : Seam.Full e S hK hc v u r C M 0)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u)
    (hb : Bulk.Size G u r b) (hw : η.val < θ.val) (δ : ℝ)
    (hE : MeasurableSet E)
    (hf : 1 ≤ G.protect) (hu : u ≤ 1)

local notation "E₀" => Route.Trace.Component.Address.E A h hs hb hw δ MeasurableSet.univ X

open Precision.Seed (Bare Mark)
open Joining.Translation.Reversal.Origin (reserved)
open Residue (Expands)
variable (C₁ L₁ : ℝ)
local notation "D₀" => reserved (E₀) C₁ L₁
set_option maxHeartbeats 1500000
open Exterior.Response (responseError Majorant omitted)
open Route.Trace (enlarge measurable_enlarge)
variable {V : Finset Site} (hX : X ⊆ V)
    {K₀ C₀ R₀ : ℝ} {f : ℕ → Flow.Family → Space → ℝ}
    (hk : 0 ≤ K₀) (hc₀ : 0 ≤ C₀)
    (hm : ∀ m, Majorant G u r X a c R₀ (K₀ * C₀^m) (f m))
    (he : ∀ m, Exterior.Response.omitted (e := e) (S := S) (v := v) (u := u) (r := r) (b := b) (a := a) m (f m))
    (ha : η.val < a.val) (ha' : a.val < θ.val) {n : ℕ}
local notation "edge₀" => K₀ * Far.mass * ((r*n/2)⁻¹)^3

def localError : Reading (Mark G u r X) :=
  fun a m => N.pre Prod.snd measurable_snd <|
    N.pre (enlarge hX) (measurable_enlarge hX) (responseError A h hs hb hw δ hf hu V a m)

theorem localError_self (m : ℕ) :
    localError A h hs hb hw δ hf hu (Subset.rfl : X ⊆ X) a m =
      N.pre Prod.snd measurable_snd (responseError A h hs hb hw δ hf hu X a m) := by
  refine Table.ext fun w => ?_
  rw [localError,N.pre_apply,N.pre_apply,N.pre_apply]
  rfl

include hk hc₀ hm he ha ha' in
theorem localError_bound (hn : 1 ≤ n) (hL : R₀ ≤ r*n/2) (hv : box n ⊆ V) (m : ℕ) :
    ‖localError A h hs hb hw δ hf hu hX a m‖ ≤ (edge₀) * C₀^m := by
  have hp := Far.mass_nonneg
  have hr₀ := hb.spacing
  refine (Table.norm_le (by positivity)).mpr fun w => ?_
  rw [localError,N.pre_apply,N.pre_apply]
  refine (Exterior.Response.local_bound (mul_nonneg hk (pow_nonneg hc₀ _))
    (one_pos.trans_le hc) hb.spacing (hm m) hn hL hv w.2 _ ?_).trans_eq (by ring)
  exact (Exterior.Response.defect A h hs hb hw δ MeasurableSet.univ hf hu
    ha ha'.le (enlarge hX w.2) m).trans
      (congrArg (Transfer.amount c w.2.val * ·) (he m V (enlarge hX w.2)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
