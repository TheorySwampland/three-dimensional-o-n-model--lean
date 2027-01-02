module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Response.Truncation

/-! An exact missing integral and the sixth-power majorant yield the weak equation required for local tests, using a single exhaustion for every order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar

open Network Network.Flow Network.Flow.Room Finset MeasureTheory Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Carrier Fiber unit)
open Acceleration.Start
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Network.Volume (Space)
open StatisticalMechanics (eventually_subset_box)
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
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem exhaustion (X : Finset Site) : Tendsto (fun i => X ∪ box i) atTop atTop := by
  refine tendsto_atTop.mpr fun A => ?_
  filter_upwards [eventually_subset_box A] with i hi
  exact hi.trans subset_union_right

local notation "U₀" => Route.Trace.Component.Address.E A h hs hb hw δ MeasurableSet.univ
local notation "T₀" => chart hf hu r η g y

theorem vanishing
    (he : ∀ (X : Finset Site) (a : Wide), η.val < a.val → a.val ≤ θ.val → ∀ n,
      ∃ (f : Flow.Family → Space → ℝ) (L K' : ℝ), 0 ≤ K' ∧
      Response.Majorant G u r X a c L K' f ∧
      Response.omitted (e := e) (S := S) (v := v) (u := u) (r := r)
        (b := b) (a := a) n f) :
    Vanishes (U₀) (T₀) := by
  intro X
  let W := fun i => X ∪ box i
  have hx : ∀ i, X ⊆ W i := fun i => subset_union_left
  refine ⟨W,hx,fun a ha hb' μ n => ?_⟩
  obtain ⟨f,L,K',hK',hf',hE'⟩ := he X a ha hb' n
  exact Response.measured A h hs hb hw δ hf hu hx (exhaustion X)
    ha hb' hK' hf' hE' μ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
