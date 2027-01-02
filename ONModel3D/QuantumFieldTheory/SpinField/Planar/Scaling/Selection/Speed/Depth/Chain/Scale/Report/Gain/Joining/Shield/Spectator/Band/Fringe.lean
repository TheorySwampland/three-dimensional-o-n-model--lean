module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.ExteriorMap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Point

/-! Reexpress the edge contribution as the original bulk observation on its restricted spatial domain. The terminal test now incorporates the same untouched letter. -/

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

def fringe (r : ℝ) (i : Site) (S : Set Network.Volume.Space) :=
  {p : Flow.Family × Network.Volume.Space | site r p.2 = i ∧ p.2 ∉ S}

theorem measurable_fringe (r : ℝ) (i : Site) (hS : MeasurableSet S) :
    MeasurableSet (fringe r i S) :=
  (((site_measurable r).comp measurable_snd) (measurableSet_singleton i)).inter
    (hS.compl.preimage measurable_snd)

def focus (a χ : Wide) (m : Space F v r {i}) (f : Table.Map (Site × Fiber F u r X)) :=
  N.pre (fun p : Site × Fiber F u r X => p.2.val)
    (measurable_subtypeVal.comp measurable_snd)
    (N.slice a (attach F v r i false χ m (Shell.test f i)))

theorem focus_at (a χ : Wide) (m : Space F v r {i}) (f : Table.Map (Site × Fiber F u r X))
    (p : Site × Fiber F u r X) :
    focus a χ m f p = attach F v r i false χ m (Shell.test f i) (a,p.2.val) := by
  rw [focus,N.pre_apply,N.slice_apply]

theorem edge_at (D : RowSpace) (hD : Bulk.Law F T u r b η D.val)
    (m : Space F v r {i}) (f : Table.Map (Site × Fiber F u r X))
    (ha : η.val ≤ a.val) (hw : Carrier F u r X w) (hy : (w,y) ∈ Bulk.domain F T)
    (hi : site r y = i) (hx : i ∈ X) :
    D.val (N.slice a (attach F v r i false χ m (Shell.test f i))) (Bulk.point F T b a w y) =
    Bulk.placed D.val F T b a (focus a χ m f) w y := by
  apply mul_left_cancel₀ (carry_pos F false (Bulk.point F T b a w y)).ne'
  refine hD.agree hw hy ha ha _ _ ?_
  intro z hz
  have hl : site r y ∈ X := hi.symm ▸ hx
  rw [Shell.test_eq _ _ (hz.enlarge le_rfl (Finset.insert_subset hl (Finset.Subset.refl _))),
    focus_at,N.slice_apply]

theorem edge_observed (hb : Bulk.Size F u r b) (hE : MeasurableSet E)
    (hS : MeasurableSet S) (D : RowSpace) (hD : Bulk.Law F T u r b η D.val)
    (m : Space F v r {i}) (ha : η.val ≤ a.val) (w : Fiber F u r X) (hi : i ∈ X)
    (he : ∀ y, site r y = i → (w.val,y) ∈ E)
    (f : Table.Map (Site × Fiber F u r X)) :
    Bulk.observed hb T a hE w f (edge F v r i χ hS.compl D m) =
    Bulk.observed hb T a (measurable_fringe r i hS) w (focus a χ m f) D.val := by
  change (∫ y in region r X, Bulk.weight F T b a E w.val y *
    Bulk.placed (edge F v r i χ hS.compl D m) F T b a f w.val y) =
    (∫ y in region r X, Bulk.weight F T b a (fringe r i S) w.val y *
      Bulk.placed D.val F T b a (focus a χ m f) w.val y)
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  by_cases hy : (w.val,y) ∈ Bulk.domain F T
  · by_cases h : site r y = i ∧ y ∉ S
    · rw [edge_density hS D m f h.1 h.2,edge_at D hD m f ha w.property hy h.1 hi]
      have h₁ : (w.val,y) ∈ Bulk.domain F T ∩ E := ⟨hy,he _ h.1⟩
      have h₂ : (w.val,y) ∈ Bulk.domain F T ∩ fringe r i S := ⟨hy,h⟩
      rw [Bulk.weight,Bulk.weight,indicator_of_mem h₁,indicator_of_mem h₂]
    have ht : (w.val,y) ∉ Bulk.domain F T ∩ fringe r i S := fun h' => h h'.2
    rw [Bulk.placed,edge_value,ite_eq_right (show ¬ (site r y = i ∧ y ∈ Sᶜ) from h),mul_zero,
      Bulk.weight,indicator_of_notMem ht,zero_mul]
  simp only [Bulk.weight,indicator_of_notMem
    (show (w.val,y) ∉ Bulk.domain F T ∩ E from fun h => hy h.1),
    indicator_of_notMem (show (w.val,y) ∉ Bulk.domain F T ∩ fringe r i S from fun h => hy h.1),
    zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
