module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Test

/-! The physical address rule satisfies the buffered split, including the seam and the effects of all pre-existing legs. -/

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

theorem actual (hS : Component.Intrinsic.Sample e T t ℓ) : Splits E := by
  constructor
  · intro V a ha j f hf w z he
    rw [← plain_value,← plain_value]
    exact Component.Contribution.symmetric A h hs hb hw hS ha (untag_symmetric hf) w z he j
  intro X Y V L R hx hy h₀ h₁ h₂ hp a ha j f hf w z
  have he : nodes (h₀.joined (w,z)).val =
      nodes (enlarge hx w).val ∪ nodes (enlarge hy z).val := nodes_join ..
  have hm := Component.Contribution.combine A h hs hb hw hS ha
    (enlarge hx w) (enlarge hy z) (h₀.joined (w,z)) (untag_match (δ := δ) h₁ z hf)
    (untag_match (δ := δ) h₂ w hf) he hp j
  rw [plain_value,plain_value,plain_value] at hm
  exact (Component.Merge.ratio_add h₀ a w z _ _ _ hm).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
