module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Crop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Volume

/-! Move a cropped labelled action between two genuine supports at the same evaluation width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band.Trace

open Shield.Frontier.Letter.Activation.Route.Trace
open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
open scoped Classical

variable {κ I Z : Type} {F : Frame κ} {u r B C K : ℝ}
    {X V W : Finset Site} {η θ a d : Wide}

open Acceleration.Start.Transfer
open Network.Volume (Space)
open Acceleration.Start.Local (region site region_measurable)
open scoped NNReal

variable {hv : X ⊆ V} {hw : X ⊆ W}
    {T : Tuning κ} {b t : ℝ} {E : Set (Flow.Family × Space)}
    {x : ℝ → Kernel} {s : ℝ≥0}

variable (hb : Bulk.Size F u r b) (hE : MeasurableSet E) (e : Bulk.Expansion x K s t)
    (hs : 0 < s) (h : ∀ y, Band.Law F T u r b η θ (x y))
    (hθ : η.val < θ.val) (hK : 1 ≤ K)

theorem volume_test (hv : X ⊆ V) (ha : η.val ≤ a.val) (hd : a.val ≤ θ.val)
    (j : ℕ) (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r V))
    (hf : ∀ z ∈ V, z ∉ X → ∀ w, f (z,w) = 0) :
    N.eval _ ((Band.bare hb hE e hs h hθ hK V).run a j (enlarge hv w)) f =
      ∫ y in region r X, Bulk.weight F T b a E w.val y * Bulk.placed (e.z j) F T b a f w.val y := by
  rw [agree (Y := X) hb hE e hs h hθ hK a ha hd j _ f (fun z hx hy => hf _ hx hy _),
    Band.kernel_eval hb (measured r X hE) e hs h hθ hK ha]
  have hsub : region r X ⊆ region r V := fun _ hy => hv hy
  have he : (fun y => Bulk.weight F T b a (crop r X E) w.val y *
      Bulk.placed (e.z j) F T b a f w.val y) =
      (region r X).indicator (fun y => Bulk.weight F T b a E w.val y *
        Bulk.placed (e.z j) F T b a f w.val y) := by
    funext y
    rw [cropped]
    by_cases hy : y ∈ region r X
    · rw [Set.indicator_of_mem hy,Set.indicator_of_mem hy]
    rw [Set.indicator_of_notMem hy,Set.indicator_of_notMem hy,zero_mul]
  simp only [enlarge]
  rw [he,setIntegral_indicator (region_measurable ..),Set.inter_eq_self_of_subset_right hsub]

theorem across_bulk :
    Across hv hw (Band.bare hb hE e hs h hθ hK V) (Band.bare hb hE e hs h hθ hK W) := by
  intro a ha hd j w f g he
  rw [volume_test hb hE e hs h hθ hK hv ha hd j w f he.left,
    volume_test hb hE e hs h hθ hK hw ha hd j w g he.right]
  refine setIntegral_congr_fun (region_measurable ..) fun y hy => ?_
  by_cases ht : (w.val,y) ∈ Bulk.domain F T ∩ E
  · have hx : site r y ∈ X := hy
    refine congrArg (Bulk.weight F T b a E w.val y * ·) ?_
    apply mul_left_cancel₀ (carry_pos F false (Bulk.point F T b a w.val y)).ne'
    exact (Band.law_coeff e hs h j).agree w.property ht.1 ha ha (.inl rfl)
      (Shell.test f (site r y)) (Shell.test g (site r y)) fun v hv' =>
        he.overlap.test (hv hx) (hw hx) rfl a v (hv'.enlarge le_rfl (insert_subset hx Subset.rfl))
  simp only [Bulk.weight,Set.indicator_of_notMem ht,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band.Trace
end
