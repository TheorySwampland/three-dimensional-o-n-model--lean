module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Occupation.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Actual

/-! The real sample addresses every old leg consistently, and only the new site contributions change on enlarging the domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar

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

variable (A : Seam.Full e s hK hc v u r M m₁ t)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val)

open Filter
open Activation.Route.Trace
open Precision.Circuit.Board (RoomFor)
open Acceleration.Support (Fiber)
open Network.Flow.Mark.Tree (nodes nodes_join)
open scoped Topology

variable {ℓ : Filter ℝ} [ℓ.NeBot] {δ : ℝ}

set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

local notation "E" => Component.Address.E A h hs hb hw δ MeasurableSet.univ

theorem screened (hS : Component.Intrinsic.Sample e T t ℓ) (hδ : u + δ ≤ r) :
    Screened E := by
  intro X V hx a ha m f hf w
  have hm := mask_match hs.fit hb.spacing hδ hx hf
  have he := Component.Contribution.active A h hs hb hw hS ha hm w (enlarge hx w)
    (by rw [Component.empty_nodes,union_empty]; rfl)
    (by rw [Component.empty_nodes]; exact fun _ hi => (notMem_empty _ hi).elim)
    (fun y hy hy' z => by rw [mask_at,ite_eq_left (mem_sdiff.mpr ⟨hy,hy'⟩)]) m
  rw [one_mul,plain_value] at he
  exact mul_left_cancel₀ (Slot.price_pos G a.val w.val).ne' he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
