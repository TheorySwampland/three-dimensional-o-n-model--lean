module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Bare

/-! Use the physical table as the fixed initial signal. The nonempty rows explicitly retain the missing boundary requirement. On the empty domain no such row exists. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc

open Network Network.Flow Network.Flow.Room Finset MeasureTheory Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Carrier Fiber unit)
open Acceleration.Start
open Acceleration.Start.Transfer (Values)
open Network.Volume (Space)
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {η a θ : Wide} {r u c b : ℝ}
    {E : Set (Flow.Family × Space)}

open Acceleration.Start.Transfer.RealArc (Stage column matrix sampled)
open Acceleration.Start.Transfer

variable {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c η o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {S : F.Solvable ι T d o W}
    {v : ℝ → Fin d → ℝ}

local notation "V₀" => Acceleration.Start.Contact.raw F o η x

open Acceleration.Start.Transfer.RealArc (Rates)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty price_empty)

variable {K M : ℝ} {hK : 0 ≤ K} {hc : 1 ≤ c} {C : Rates}
    (A : Seam.Full e S hK hc v u r C M 0)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u)
    (hb : Bulk.Size G u r b) (hw : η.val < θ.val)

open Route
open scoped NNReal

variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    (R : Decision I) {C₁ : ℝ} {τ : ℝ≥0} (J : Z → I → Input G T u r b η C₁ τ 0)
    (hC : 1 ≤ C₁) (hτ : 0 < τ)
    (hf : 1 ≤ G.protect) (hu : u ≤ 1) (X : Finset Site)

local notation "D₀" => Trace.body A h hs hb hw R J hC hτ X
local notation "T₀" => unmarked hf hu r X I Z η g y
local notation "K₀" => Acceleration.Start.Transfer.amount c

variable [IsEmpty I] (ha : η.val < a.val) (ha' : a.val < θ.val)

theorem unmarked_motion
    (hD : ∀ β : Wide, a.val ≤ β.val → β.val ≤ θ.val → ∀ w : Label.State I Z G u r X,
      0 < w.2.val.1 → ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (fun y => V₀ y w.2.val)
        (Seam.Full.response e S v b (R.cell w.1.seen none) s β w.2 (fun _ => V₀ s)) s) :
    Motion ((D₀).record.tighten ha ha') T₀ 0 := by
  refine ⟨fun β _ _ => (unmarked_analytic e hf hu r X I Z).self_of_nhds β,?_⟩
  intro β hβ hβ' w
  have hη := ha.le.trans hβ
  have he := unmarked_value e hf hu r X I Z
  refine (bare_answers A h hs hb hw R J hC hτ hf hu X hη w).unprice
    (V := fun s => V₀ s w.2.val) (Slot.price_pos ..).ne'
    (he.mono fun _ he => he β hη w) ?_
  rcases Nat.eq_zero_or_pos w.2.val.1 with h₀|hp
  · exact .of_forall fun s => vacant_deriv (e := e) (S := S) (v := v) (b := b) X w.2 h₀ s _ β
  exact hD β hβ hβ' w hp

omit [Fintype I] [DecidableEq I] [Fintype Z] [IsEmpty I] [Fintype κ]
  [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem sample_initial (β : Wide) (hβ : η.val ≤ β.val) (w : Label.State I Z G u r X)
    (e : Acceleration.Start.Local.Repricing F G c η o g x y) :
    Slot.price G η.val w.2.val * T₀ η 0 w =
      Slot.price G β.val w.2.val * T₀ β 0 w := by
  have ht := (unmarked_value e hf hu r X I Z).self_of_nhds
  exact (ht η le_rfl w).trans (ht β hβ w).symm

omit [IsEmpty I] in
theorem unmarked_unit (hM : Motion ((D₀).record.tighten ha ha') T₀ 0)
    {β : Wide} (hβ : a.val ≤ β.val) (hβ' : β.val ≤ θ.val) (z : Z) (t : ℝ) :
    series ((D₀).signal (T₀ η 0)) β
      (vacuum β (Route.Body.initial I z G u r X)) t = 1 :=
  signal_unit (D₀) (T₀ η 0) ha ha' hβ hβ' hM
    (fun w => sample_initial hf hu X β (ha.le.trans hβ) w e)
    ((unmarked_vacuum e hf hu r X I z).mono fun _ hh => hh β (ha.le.trans hβ)) t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc
end
