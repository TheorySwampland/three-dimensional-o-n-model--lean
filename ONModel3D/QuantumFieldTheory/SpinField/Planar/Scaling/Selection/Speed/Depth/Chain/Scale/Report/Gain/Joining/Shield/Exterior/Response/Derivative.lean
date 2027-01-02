module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Response.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Residual

/-! The price cancels in the defect at every order, including the analytic variation of the physical table. -/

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

open Residue (Expands)

local notation "U₀" => fun q : Wide => onChart hf hu r X η q g y
local notation "L₀" => fun t => Seam.Full.response e S v b E t a
local notation "M₀" => Transfer.amount c
local notation "T₀" => Arc.reading (U₀) 0


omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem coefficient (e : Acceleration.Start.Local.Repricing F G c η o g x y)
    (hc : 1 ≤ c) (ha : η.val ≤ a.val) (w : Fiber G u r X) (j : ℕ) :
    Slot.price G a.val w.val * T₀ a j w =
      M₀ w.val * Arc.coeff 0 (fun t => V₀ t w.val) j := by
  let p := Slot.price G a.val w.val
  have he := Arc.expands (onChart_analytic hf hu g y r X η a e.right e.second)
  have hh : Expands (fun t => M₀ w.val * V₀ t w.val) (fun n => p * T₀ a n w) := by
    filter_upwards [he.map (Table.eval w),marked_scalar (r := r) (X := X) hf hu e ha] with t ht hv
    simp only [Function.comp_apply,zero_add,Table.eval_apply] at ht
    rw [← hv w]
    exact (ht.mul_left p).congr_fun fun i => mul_left_comm ..
  exact (analytic_and_coeff (L := fun t => V₀ t w.val)
    (pow_ne_zero _ (one_pos.trans_le hc).ne') hh).2 j

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem scaled (e : Acceleration.Start.Local.Repricing F G c η o g x y)
    (hc : 1 ≤ c) {B : ℝ} (D : Precision.Seed.Bare G u r X η θ B) :
    (plain D).Scaled T₀ := by
  constructor
  intro a b ha hab _ j w
  exact (coefficient hf hu e hc ha w j).trans (coefficient hf hu e hc (ha.trans hab) w j).symm

theorem defect (ha : η.val < a.val) (hb' : a.val ≤ θ.val)
    (w : Fiber G u r X) (n : ℕ) :
    Slot.price G a.val w.val * Duhamel.residual (plain (E₀)) T₀ a n w =
      M₀ w.val * (Arc.coeff 0 (fun t => L₀ t w (fun _ => V₀ t)) n -
        ((n+1:ℕ):ℝ) * Arc.coeff 0 (fun t => V₀ t w.val) (n+1)) := by
  have hd := Route.Trace.Component.Address.E_natural A h hs hb hw δ hE X
  rw [Duhamel.residual_apply (closed_natural (plain_closed _ hd))
      (scaled hf hu e hc _) ha hb',mul_sub,mul_sub,
    mul_left_comm (Slot.price ..) ((n+1:ℕ):ℝ),coefficient hf hu e hc ha.le,
    mul_left_comm ((n+1:ℕ):ℝ)]
  exact congrArg (· - _) (actual A h hs hb hw δ hE hf hu ha.le hb' w n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Response
end
