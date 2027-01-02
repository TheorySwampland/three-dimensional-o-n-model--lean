module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Aperture.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Aperture.Coherent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Support

/-! Evaluate the narrow insertion at the very vector and real parameter of the broad trajectory. The final graph lies in the original measurement cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Aperture

open Finset Filter
open scoped Classical Topology
open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Start
open scoped NNReal

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {a₀ θ : Wide}
    {r δ K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c a₀ o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {v : ℝ → Fin d → ℝ}
    {b t : ℝ} {M : Rates} {m₁ : ℝ}

variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    (A : Seam.Full e s hK hc v (r*(1/2+δ)) r M m₁ 0)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T (r*(1/2+δ)))
    (hb : Bulk.Size G (r*(1/2+δ)) r b)
    (hw : a₀.val < θ.val)

variable {X Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}

open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (unit)

open Precision.Seed (Bare)
open Acceleration.Support (Fiber)
set_option maxHeartbeats 800000
open Calibration.Parent.Seed.Shell (shell atSite)
open Slot (price price_pos)
open Residue (Expands)
variable {a : Wide}
variable {u₁ : ℝ} {M₁ : Rates} {m₂ : ℝ}
    (A₁ : Seam.Full e s hK hc v u₁ r M₁ m₂ 0)
    (hs₁ : Acceleration.Start.Contact.Setup G T u₁)
    (hb₁ : Bulk.Size G u₁ r b) (hu : u₁ ≤ (r*(1/2+δ)))

open Precision.Count (Connected)
open Acceleration

variable {H : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Source G (r*(1/2+δ)) r θ E) {B : ℝ}
    (J : Bare.Rooted G (r*(1/2+δ)) r H a₀ θ B)
    {C L u : ℝ} {hH : 0 ≤ H} (hx : Connected H X)
    (hr : r/2 ≤ u₁) (hv : r*(1/2+δ) ≤ u)

local notation "P" => settled A₁ h hs₁ hb₁ hw MeasurableSet.univ X
local notation "Q₀" => settled A h hs hb hw MeasurableSet.univ X

theorem recovery (he : ∀ a : Wide, a₀.val ≤ a.val → a.val ≤ θ.val → ∀ i w,
    (J.atSupport X hx).unmarked.run a i w = (Q₀).unmarked.run a i w)
    (w : E) (hsum : (t,w) ∈ Metric.eball 0 (((J.system C L hH).insertion X hx).recipe S).series.radius) :
    HasSum (fun n => includeCell G r (hu.trans hv) (Finset.Subset.refl X)
      (((P).unmarked.recipe (restrictSource S hr)).series n (fun _ => (t,w))))
      (Bundle.extend G r hv X ((((J.system C L hH).insertion X hx).recipe S).series.sum (t,w))) := by
  have h₀ : Corresponds hu P Q₀ := fun _ ha _ =>
    settled_run A h hs hb hw A₁ hs₁ hb₁ hu MeasurableSet.univ ha
  rw [system_recipe] at hsum ⊢
  refine ((((J.atSupport X hx).unmarked.recipe S).series.hasSum hsum).mapL
    (Bundle.extend G r hv X)).congr_fun fun n => ?_
  rw [token_series _ _ he,h₀.series (S := restrictSource S hr) (T := S) rfl
    (settled_located A₁ h hs₁ hb₁ hw MeasurableSet.univ X)
    (settled_located A h hs hb hw MeasurableSet.univ X)]
  exact (Bundle.extend_twice hv hu _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Aperture
end
