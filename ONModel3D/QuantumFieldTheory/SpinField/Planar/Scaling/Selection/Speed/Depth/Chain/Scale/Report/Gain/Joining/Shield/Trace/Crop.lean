module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Rows

/-! Restrict only the bulk insertion region. All magnetic graphs remain in the original chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Route.Trace

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Precision.Seed (Bare Mark)

variable {κ I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    {F : Frame κ} {u r B C K : ℝ} {X Y : Finset Site} {η θ a d : Wide}
open Acceleration.Start.Local (Row budget budget_nonneg region site)
open Acceleration.Start.Contact (PointRow length_le)
open Acceleration.Start.Transfer
open scoped NNReal
open Network.Volume (Space)

variable {T : Tuning κ} {b t : ℝ} {E : Set (Flow.Family × Space)}
    {x : ℝ → Kernel} {s : ℝ≥0}

def crop (r : ℝ) (Y : Finset Site) (E : Set (Flow.Family × Space)) :=
  E ∩ Prod.snd ⁻¹' region r Y

theorem measured (r : ℝ) (Y : Finset Site) (hE : MeasurableSet E) :
    MeasurableSet (crop r Y E) :=
  hE.inter (measurable_snd (Acceleration.Start.Local.region_measurable _ _))

theorem cropped (r : ℝ) (Y : Finset Site) (F : Frame κ) (T : Tuning κ) (b : ℝ)
    (a : Wide) (w : Flow.Family) (y : Space) :
    Bulk.weight F T b a (crop r Y E) w y =
      (region r Y).indicator (Bulk.weight F T b a E w) y := by
  by_cases hy : y ∈ region r Y
  · simp only [Bulk.weight,crop,Set.indicator,Set.mem_inter_iff,Set.mem_preimage,hy,
      and_true,ite_true]
  have hn : (w,y) ∉ Bulk.domain F T ∩ crop r Y E := fun h => hy h.2.2
  rw [Bulk.weight,Set.indicator_of_notMem hn,Set.indicator_of_notMem hy]

theorem cost_crop (h : Y ⊆ X) (F : Frame κ) (T : Tuning κ) (b : ℝ)
    (a : Wide) (r : ℝ) (E : Set (Flow.Family × Space)) (w : Flow.Family) :
    (∫ y in region r X, |Bulk.weight F T b a (crop r Y E) w y|) =
      ∫ y in region r Y, |Bulk.weight F T b a E w y| := by
  have hs : region r Y ⊆ region r X := fun _ hy => h hy
  have he : (fun y => |Bulk.weight F T b a (crop r Y E) w y|) =
      (region r Y).indicator (fun y => |Bulk.weight F T b a E w y|) := by
    funext y
    rw [cropped]
    by_cases hy : y ∈ region r Y
    · rw [Set.indicator_of_mem hy,Set.indicator_of_mem hy]
    rw [Set.indicator_of_notMem hy,Set.indicator_of_notMem hy,abs_zero]
  rw [he,setIntegral_indicator (Acceleration.Start.Local.region_measurable ..),
    Set.inter_eq_self_of_subset_right hs]

def EqualOn (Y : Finset Site) (D D' : Bare F u r X η θ B) : Prop :=
  ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ i w (f : Table.Map (Site × Fiber F u r X)),
    (∀ z, z.1 ∈ X → z.1 ∉ Y → f z = 0) → N.eval _ (D.run a i w) f = N.eval _ (D'.run a i w) f

theorem EqualOn.prefix {D D' : Bare F u r X η θ B} (h : EqualOn Y D D')
    (R : Bare F u r X η θ C) : EqualOn Y (R.add D) (R.add D') := by
  intro a ha hb i w f hf
  simp only [Bare.add,map_add,_root_.add_apply,h a ha hb i w f hf]

end Activation.Route.Trace

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
