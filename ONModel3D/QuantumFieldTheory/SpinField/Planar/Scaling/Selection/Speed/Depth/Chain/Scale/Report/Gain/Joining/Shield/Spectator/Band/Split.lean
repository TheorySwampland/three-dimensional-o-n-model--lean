module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Fringe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Credit

/-! Separate the center and the boundary directly on the sampled coefficient. This only applies on a fresh cell, where the old graph leaves its complete core free. -/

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
open Acceleration.Start.Local (region)
variable {E : Set (Flow.Family × Network.Volume.Space)}

open Precision.Seed (Bare)
variable {K : ℝ} {ρ : ℝ≥0} (hb : Bulk.Size F u r b)
    (hE : MeasurableSet E) (ha : η.val ≤ a.val)

include ha in
theorem input_observed (z : Input F T u r b η θ K ρ 0)
    (hs : 0 < ρ) (hw : η.val < θ.val) (hK : 1 ≤ K)
    (j : ℕ) (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ ((bare hb hE z.expansion hs z.law hw hK X).run a j w) f =
      Bulk.observed hb T a hE w f (z.expansion.z j) :=
  kernel_eval hb hE z.expansion hs z.law hw hK ha j w f

variable {R : Type} (hS : MeasurableSet S)

include ha in
theorem split (z : Input F T u r b η θ K ρ 0)
    (hs : 0 < ρ) (hw : η.val < θ.val) (hK : 1 ≤ K)
    (j : ℕ) (m : Space F u r {i}) (d : Finset R) (B : R → RowSpace)
    (n : R → Space F v r {i})
    (hz : z.expansion.z j = center F u r i θ hS (volume.real S)⁻¹ m +
      ∑ q ∈ d, edge F v r i χ hS.compl (B q) (n q))
    (hB : ∀ q, Bulk.Law F T u r b η (B q).val)
    (w : Fiber F u r X) (hi : i ∈ X) (hv : 0 < volume.real S)
    (he : ∀ y, site r y = i → (w.val,y) ∈ E)
    (hp : ∀ y ∈ S, (w.val,y) ∈ Bulk.domain F T ∧ site r y = i)
    (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ ((bare hb hE z.expansion hs z.law hw hK X).run a j w) f =
      attach F u r i true θ m (Shell.test f i) (a,w.val) +
        ∑ q ∈ d, Bulk.observed hb T a (measurable_fringe r i hS) w
          (focus a χ (n q) f) (B q).val := by
  rw [input_observed hb hE ha,hz,map_add,map_sum]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun q _ =>
    edge_observed hb hE hS _ (hB q) (n q) ha w hi he f)
  exact center_average hb hS hv hi m f (w := w.val) (E := E) (T := T)
    (fun y hy => ⟨⟨(hp y hy).1,he y (hp y hy).2⟩,(hp y hy).2⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
