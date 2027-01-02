module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Response.Truncation

/-! Read the entire physical forcing through the reserved operation. The reserve changes the allowable cost but leaves every unmarked entry intact. -/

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
local notation "Y₀" => markedChart hf hu g y r X η
local notation "R₀" => residual (marked (D₀)) (slice hf hu g y r X η)
set_option maxHeartbeats 1500000
open Exterior.Response (responseError)
local notation "Ξ" => responseError A h hs hb hw δ hf hu X a
local notation "P₀" => Arc.reading (fun j => onChart hf hu r X η j g y) 0

theorem signal (ha : η.val < a.val) (ha' : a.val ≤ θ.val) (m : ℕ) :
    R₀ a m = N.pre Prod.snd measurable_snd (Ξ m) := by
  have hn := Route.Trace.Component.Address.E_natural A h hs hb hw δ MeasurableSet.univ X
  have hn' := Joining.Translation.Reversal.Origin.reserved_natural _ C₁ L₁ hn
  have ha₀ := RealArc.sample_analytic e
  rw [project_residual (D₀) hf hu g y hn' ha₀ ha ha']
  refine congrArg _ (Table.ext fun w => ?_)
  rw [responseError,residual_apply (closed_natural (plain_closed _ hn'))
    (plain_scaled _ hf hu g y ha₀) ha ha',residual_apply (closed_natural (plain_closed _ hn))
    (plain_scaled _ hf hu g y ha₀) ha ha']
  rfl

theorem neutral (ha : η.val < a.val) (ha' : a.val ≤ θ.val) (m : ℕ) :
    N.eval _ (Acceleration.Support.point a (unit G u r X)) (Ξ m) = 0 := by
  let w : Mark G u r X := (∅,unit G u r X)
  have he := empty_response A h hs hb hw δ MeasurableSet.univ hf hu 0 0 ha ha' w rfl m
  rw [signal A h hs hb hw δ hf hu 0 0 ha ha'] at he
  have hh : Ξ m (unit G u r X) = 0 := (N.pre_apply Prod.snd measurable_snd (Ξ m) w).symm.trans he
  rw [Acceleration.Support.point,map_smul,_root_.smul_apply,N.eval_dirac,hh,smul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
