module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Contribution.Region
import Mathlib.Tactic.Ring

/-! Restore the fixed coefficient of an exterior letter in the real power series of the bulk kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Start
open Finset
open scoped NNReal Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {a₀ θ : Wide}
    {r u K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c a₀ o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {v : ℝ → Fin d → ℝ}
    {b t : ℝ} {M : Rates} {m₁ : ℝ}

variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    (A : Seam.Full e s hK hc v u r M m₁ t)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val)

variable {X V Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
set_option maxHeartbeats 800000

open Filter
open Acceleration.Start.Local (region)
open Network.Flow.Mark.Tree (nodes)
open scoped Topology
variable {a : Wide} {ℓ : Filter ℝ} [ℓ.NeBot] {U : Finset Site}
  {P : Table.Map (Site × Fiber G u r X)} {Q : Table.Map (Site × Fiber G u r U)}
  {k δ : ℝ} {o' : Flow.Family} {D' : Set (Flow.Family × Network.Volume.Space)}

open Acceleration.Start.Local (site)
open Network.Volume (Space)
open Transfer.Bulk (display)
open Transfer (amount)
variable {p : Flow.Family} {S : Set Space} {Y₀ : Site → Values}
variable (hS : Intrinsic.Sample e T t ℓ) (ha : a₀.val ≤ a.val)

def HasPrice (a : Wide) (c : ℝ) (p : Flow.Family)
    (P : Table.Map (Site × Fiber G u r X)) (Y₀ : Site → Values) : Prop :=
  ∀ y, Slot.price G a.val y.2.val * P y =
    Transfer.amount c p * (Transfer.amount c y.2.val * Cell.attach G p (Y₀ y.1) y.2.val)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem HasPrice.paid (hP : HasPrice a c p P Y₀) (hc : 1 ≤ c) :
    ∀ y, Slot.price G a.val y.2.val * ((Transfer.amount c p)⁻¹ • P) y =
      Transfer.amount c y.2.val * Cell.attach G p (Y₀ y.1) y.2.val := by
  intro y
  have he : ((Transfer.amount c p)⁻¹ • P) y = (Transfer.amount c p)⁻¹ * P y :=
    (map_smul (Table.eval y) _ _).trans (smul_eq_mul ..)
  have hn : Transfer.amount c p ≠ 0 := (pow_pos (one_pos.trans_le hc) _).ne'
  rw [he,mul_left_comm,hP,inv_mul_cancel_left₀ hn]

include h hs hb hw ha in
theorem expansion (hP : HasPrice a c p P Y₀) (hD : MeasurableSet D)
    (w : Fiber G u r X) (q : ℝ) (hq : ‖q‖ < (A.stage.U:ℝ))
    (hv : Transfer.Scalar G a₀ (RealArc.sample G g a₀ y (t+q)) c (Contact.raw F o a₀ x (t+q))) :
    HasSum (fun n => q^n * Component.value (Trace.volumeRow A h hs hb hw hD X) a n P w)
      (Transfer.amount c p * (Transfer.amount c w.val * ∫ y' in region r X,
        display G T b r D (Contact.raw F o a₀ x (t+q)) (fun i => Cell.attach G p (Y₀ i))
          (RealArc.column e s v (t+q)) (RealArc.matrix e s (t+q))
          (RealArc.sampled (RealArc.shrink s) a₀ x (t+q)) w.val y')) := by
  have hr := NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.stage.bulk_small)
  have h₁ := RealArc.bulk_read e s hc v h hs hb ha hw A.stage.bulk_one hr q hq
    hv hD A.stage.bulk w ((Transfer.amount c p)⁻¹ • P) (fun i => Cell.attach G p (Y₀ i)) (hP.paid hc)
  have hn : Transfer.amount c p ≠ 0 := (pow_pos (one_pos.trans_le hc) _).ne'
  refine (h₁.mul_left (Transfer.amount c p)).congr_fun fun n => ?_
  rw [map_smul,smul_eq_mul,mul_left_comm (Transfer.amount c p),mul_left_comm (Transfer.amount c p),
    mul_inv_cancel_left₀ hn]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
