module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Motion

/-! A fresh marked letter uses the same explicit rule at every stage. Inside its core it carries its own response and on the edge it is appended after the old response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Network Network.Flow Filter MeasureTheory Set
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start.Transfer
open Acceleration.Start (damp damp_bound price_damp)
open Acceleration.Support (Carrier Fiber Space joined)
open scoped Classical Topology NNReal

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X : Finset Site}
    {i : Site} {a a' θ χ : Wide} {w z : Flow.Family} {first : Bool}
open Acceleration.Start.Local (site site_measurable)
variable {T : Tuning κ} {b : ℝ} {η : Wide} {y : Network.Volume.Space}
    {S : Set Network.Volume.Space} {B : Kernel}
open Precision.Seed (Bare)

variable {P Q K L c : ℝ} {ρ : ℝ≥0} {U : ℝ → Space F v r {i}}
    {A : ℝ → Kernel} (D : Bare F u r {i} η θ P) (hA : ∀ t, Bulk.Law F T u r b η (A t))
    (hw : θ.val < χ.val) (hv : v ≤ u)
    (hS : MeasurableSet S)

def letter (U : ℝ → Space F v r {i}) (t : ℝ) : Kernel :=
  center F u r i θ hS (volume.real S)⁻¹ (response D hw hv U (deriv U) t) +
    edge F v r i χ hS.compl (bundle (hA t).normal) (U t)

theorem letter_law (U : ℝ → Space F v r {i}) (t : ℝ) :
    Law F T u r b η θ (letter D hA hw hv hS U t) :=
  (center_law hS _ _).add (edge_law hS.compl _ _ (hA t) hv hw.le)

def letterRate (θ χ : Wide) (c P Q K L : ℝ) :=
  c * responseRate θ χ P K L + 2*(Q*K)

variable (hc : 1 ≤ c) (hd : 2^3 * eraseCost F * |(volume.real S)⁻¹| ≤ c)
    (hQ : 1 ≤ Q) (hρ : 0 < ρ) (a : Bulk.Expansion A Q ρ 0)

def letterGerm (e : Motion K L U) :
    Germ (letterRate θ χ c P Q K L) (letter D hA hw hv hS U) :=
  ((responseGerm D hw hv e.original e.slope).linear
    (center F u r i θ hS (volume.real S)⁻¹) hc ((center_norm ..).trans hd)).add
    (((rowGerm hQ hρ (fun t => (hA t).normal) a).contract
      (frame r i hS.compl) (frame_norm r i hS.compl)).bilinear
        (e.original.contract (attach F v r i false χ) attach_norm)
        (ContinuousLinearMap.compL ℝ _ _ _) (ContinuousLinearMap.norm_compL_le ..))

theorem letter_coeff (e : Motion K L U) (j : ℕ) :
    (letterGerm D hA hw hv hS hc hd hQ hρ a e).z j =
      center F u r i θ hS (volume.real S)⁻¹
        (direct F r i hw hv (e.slope.z j) +
        ∑ p ∈ _root_.Finset.HasAntidiagonal.antidiagonal j, localStep D hw hv p.1 (e.original.z p.2)) +
      ∑ p ∈ _root_.Finset.HasAntidiagonal.antidiagonal j,
        edge F v r i χ hS.compl (bundle (a.normal p.1)) (e.original.z p.2) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
