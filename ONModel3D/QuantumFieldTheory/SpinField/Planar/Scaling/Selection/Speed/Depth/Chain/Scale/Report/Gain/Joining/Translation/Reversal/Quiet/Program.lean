module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Cropped

/-! Use the original single-use decisions, marked updates and total budget. Only the old-leg reports stop adding sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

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
variable (R : Decision I) {C : ℝ} {τ : ℝ≥0} (E : Z → I → Input G T u r b a₀ C τ t)
    (hC : 1 ≤ C) (hτ : 0 < τ)

open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (unit)

open Precision.Seed (Bare)
open Acceleration.Support (Fiber)
set_option maxHeartbeats 800000

def program (X : Finset Site) :
    Kernels I Z G u r X a₀ θ (Stage.rate G T b r d M + m₁) (Bulk.rate G T b r C)
      (fee G T b r C Z) :=
  { full A h hs hb hw R E hC hτ X with
    ordinary := fun S => settled A h hs hb hw (R.measurable S none) X
    ordinary_priced := fun S => settled_natural A h hs hb hw (R.measurable S none) X }

def trimmed (hYX : Y ⊆ X) :
    Kernels I Z G u r X a₀ θ (Stage.rate G T b r d M + m₁) (Bulk.rate G T b r C)
      (fee G T b r C Z) :=
  { reduced A h hs hb hw R E hC hτ hYX with
    ordinary := fun S => settled A h hs hb hw (measured r Y (R.measurable S none)) X
    ordinary_priced := fun S =>
      settled_natural A h hs hb hw (measured r Y (R.measurable S none)) X }

theorem trimmed_cost (hYX : Y ⊆ X) :
    Cheap (trimmed A h hs hb hw R E hC hτ hYX) Y where
  direct S := settled_cost A h hs hb hw (R.measurable S none) hYX
  marked := (cheap A h hs hb hw R E hC hτ hYX).marked

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
