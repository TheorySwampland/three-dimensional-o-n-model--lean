module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Response.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Plain

/-! At any fixed input, the full finite-domain response is the convolution of the unmarked address rule with the physical chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Response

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

local notation "E₀" => Route.Trace.Component.Address.E A h hs hb hw δ hE X
set_option maxHeartbeats 1500000

local notation "U₀" => fun q : Wide => onChart hf hu r X η q g y
local notation "L₀" => fun t => Seam.Full.response e S v b E t a
local notation "M₀" => Transfer.amount c

theorem answers (ha : η.val ≤ a.val) (w : Fiber G u r X) :
    Arc.Answers (fun j => (plain (E₀)).run a j w) ((U₀) a) (Slot.price G a.val w.val)
      (M₀ w.val) 0 (fun t => L₀ t w (fun _ => V₀ t)) := by
  filter_upwards [A.forward h hs hb hw hE,marked_scalar (r := r) (X := X) hf hu e ha]
    with t ht hv
  let P := N.pre (Prod.snd : Site × Fiber G u r X → Fiber G u r X) measurable_snd
    ((U₀) a (0+t))
  have hp (q : Site × Fiber G u r X) :
      Slot.price G a.val q.2.val * P q = M₀ q.2.val * V₀ (0+t) q.2.val := by
    unfold P
    rw [N.pre_apply,zero_add]
    exact hv q.2
  have hm := ht ha w P (fun _ => V₀ (0+t)) hp
  refine HasSum.congr_fun hm fun j => ?_
  rw [plain,N.eval_reindex,Route.Trace.Component.Address.E_forget]

theorem analytic (ha : η.val ≤ a.val) (hb' : a.val ≤ θ.val) (w : Fiber G u r X) :
    AnalyticAt ℝ (fun t => L₀ t w (fun _ => V₀ t)) 0 ∧
    ∀ n, Slot.price G a.val w.val *
      (∑ i ∈ range (n+1), N.eval _ ((plain (E₀)).run a i w)
        (Arc.coeff 0 ((U₀) a) (n-i))) =
      M₀ w.val * Arc.coeff 0 (fun t => L₀ t w (fun _ => V₀ t)) n := by
  have ht := onChart_analytic hf hu g y r X η a e.right e.second
  exact analytic_and_coeff (pow_ne_zero _ (one_pos.trans_le hc).ne')
    (expansion (D := plain (E₀)) (T := U₀) ha hb' ht w
      (answers A h hs hb hw δ hE hf hu ha w))

theorem actual (ha : η.val ≤ a.val) (hb' : a.val ≤ θ.val) (w : Fiber G u r X) (n : ℕ) :
    Slot.price G a.val w.val *
      (∑ i ∈ range (n+1), N.eval _ ((plain (E₀)).run a i w)
        (Arc.coeff 0 ((U₀) a) (n-i))) =
      M₀ w.val * Arc.coeff 0 (fun t => L₀ t w (fun _ => V₀ t)) n :=
  (analytic A h hs hb hw δ hE hf hu ha hb' w).2 n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Response
end
