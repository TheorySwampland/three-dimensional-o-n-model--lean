module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Edge

/-! Integrating over the core cancels both the artificial sphere and the chosen distribution. The remaining integral is precisely the old graph response with the new letter attached. -/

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

open Acceleration.Start.Local (region region_measurable)
variable {E : Set (Flow.Family × Network.Volume.Space)}

theorem center_density (hb : Bulk.Size F u r b) (hS : MeasurableSet S) (d : ℝ)
    (m : Space F u r {i}) (f : Table.Map (Site × Fiber F u r X))
    (hp : ∀ y ∈ S, (w,y) ∈ Bulk.domain F T ∩ E ∧ site r y = i) :
    Bulk.weight F T b a E w y *
      Bulk.placed (center F u r i θ hS d m) F T b a f w y =
      S.indicator (fun _ => d * attach F u r i true θ m (Shell.test f i) (a,w)) y := by
  rw [Bulk.placed,center_value]
  by_cases hy : y ∈ S
  · obtain ⟨hx,hi⟩ := hp y hy
    rw [ite_eq_left ⟨hi,hy⟩,indicator_of_mem hy,hi,share_paid hb _ _ E hx]
  rw [ite_eq_right (fun h => hy h.2),mul_zero,indicator_of_notMem hy]

theorem center_average (hb : Bulk.Size F u r b) (hS : MeasurableSet S)
    (hV : 0 < volume.real S) (hi : i ∈ X)
    (m : Space F u r {i}) (f : Table.Map (Site × Fiber F u r X))
    (hp : ∀ y ∈ S, (w,y) ∈ Bulk.domain F T ∩ E ∧ site r y = i) :
    (∫ y in region r X, Bulk.weight F T b a E w y *
      Bulk.placed (center F u r i θ hS (volume.real S)⁻¹ m) F T b a f w y) =
      attach F u r i true θ m (Shell.test f i) (a,w) := by
  have he : S ⊆ region r X := fun y hy =>
    show site r y ∈ X from (hp _ hy).2.symm ▸ hi
  simp_rw [center_density hb hS _ m f hp]
  rw [setIntegral_indicator hS,inter_eq_self_of_subset_right he,
    setIntegral_const,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hV.ne',one_mul]

theorem edge_density (hS : MeasurableSet S) (D : RowSpace) (m : Space F v r {i})
    (f : Table.Map (Site × Fiber F u r X)) (hy : site r y = i) (hs : y ∉ S) :
    Bulk.placed (edge F v r i χ hS.compl D m) F T b a f w y =
      D.val (N.slice a (attach F v r i false χ m (Shell.test f i))) (Bulk.point F T b a w y) := by
  rw [Bulk.placed,edge_value,ite_eq_left ⟨hy,hs⟩,hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
