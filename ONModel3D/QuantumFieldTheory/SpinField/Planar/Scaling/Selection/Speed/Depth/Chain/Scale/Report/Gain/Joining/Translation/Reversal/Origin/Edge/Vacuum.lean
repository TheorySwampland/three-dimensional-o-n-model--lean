module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Defect

/-! The registered vacuum has ordinary mass one and zero first discrepancy on every admissible finite chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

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

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem true_empty (h₀ : y 0 = G.slice g η.width) (hy : AnalyticAt ℝ y 0)
    (ha : η.val ≤ a.val) (X : Finset Site) :
    N.eval _ (Acceleration.Support.point a (unit G u r X)) (onChart hf hu r X η a g y 0) = 1 := by
  have hm := (Joining.Translation.Reversal.Direct.Stack.matched η hy h₀).self_of_nhds
  rw [Acceleration.Support.point,map_smul,_root_.smul_apply,N.eval_dirac,smul_eq_mul,
    onChart,Arc.change_value hf hu ha,hm,Flow.value,ite_eq_left (show (unit G u r X).val.1 = 0 from rfl)]

theorem physical_empty (ha : η.val < a.val) (ha' : a.val < θ.val) :
    N.eval _ (Acceleration.Support.point a (unit G u r X)) (discrepancyTable hf hu g y (E₀) a) = 0 := by
  rw [Acceleration.Support.point,map_smul,_root_.smul_apply,N.eval_dirac,smul_eq_mul,
    physical_entry A h hs hb hw δ hE hf hu ha ha']
  have hd : (fun t => V₀ t (unit G u r X).val) = fun _ => (1 : ℝ) := by
    funext t
    rw [Acceleration.Start.Contact.raw,Flow.value,ite_eq_left (show (unit G u r X).val.1 = 0 from rfl)]
  rw [hd,deriv_const',Arc.response_vacant,sub_zero,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
