module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Band.Program

/-! The smaller support uses the same marked decisions on the same graph. The total over all available letters is charged to the restricted chart exactly once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band.Trace

open Shield.Frontier.Letter.Activation.Route.Trace
open Finset
open scoped Classical Topology
open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Start
open scoped NNReal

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


variable {X Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}

open Acceleration.Start.Local (budget)
variable (R : Decision I) {C : ℝ} {τ : ℝ≥0} (E : Z → I → Band.Input G T u r b a₀ θ C τ t)
    (hC : 1 ≤ C) (hτ : 0 < τ)

open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (unit)

open Precision.Seed (Bare)
open Acceleration.Support (Fiber)
set_option maxHeartbeats 800000

def trimmed (hYX : Y ⊆ X) :
    Kernels I Z G u r X a₀ θ (Stage.rate G T b r d M + m₁) (Bulk.rate G T b r C)
      (fee G T b r C Z) where
  ordinary S := settled A h hs hb hw (measured r Y (R.measurable S none)) X
  localPart S i z := selected R (E z) hb hτ hw hC Y S i
  ordinary_priced S := settled_natural A h hs hb hw (measured r Y (R.measurable S none)) X
  local_priced S i z := Band.bare_natural hb (measured r Y (R.measurable S (some i)))
    (E z i).expansion hτ (E z i).law hw hC X
  positive := (Band.patch R E hb hτ hw hC X).positive
  total a _ _ j S w := by
    have hb' : budget G Y w.val ≤ budget G X w.val :=
      add_le_add (Nat.cast_le.mpr (card_le_card hYX)) le_rfl
    refine (collect hC a j S w Y (fun i z => selected R (E z) hb hτ hw hC Y S i)
      (fun z => credit R (E z) hb hτ hw hC hYX a j S Sᶜ w)).trans ?_
    exact mul_le_mul_of_nonneg_right hb' (pow_nonneg (Band.patch R E hb hτ hw hC X).positive _)

theorem trimmed_cost (hYX : Y ⊆ X) :
    Cheap (trimmed A h hs hb hw R E hC hτ hYX) Y where
  direct S := settled_cost A h hs hb hw (R.measurable S none) hYX
  marked a _ _ j S w := collect hC a j S w Y
    (fun i z => selected R (E z) hb hτ hw hC Y S i)
    (fun z => credit R (E z) hb hτ hw hC hYX a j S Sᶜ w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band.Trace
end
