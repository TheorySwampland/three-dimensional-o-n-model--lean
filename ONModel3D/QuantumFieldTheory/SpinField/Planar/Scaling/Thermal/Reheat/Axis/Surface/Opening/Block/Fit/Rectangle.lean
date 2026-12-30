module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Fit.Noisy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Distance.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Placement.Test
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Panel.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Transfer.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Every converging rectangle and its exterior predict a remote
observation using the same thermal calibration. In particular this
applies to the physical preimages of two separated regions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Distance

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Planar.Recovery (location Cut)
open Recovery.Block (Generates Contains)
open Recovery.Block.Distance (Gap)
open Recovery.Block.Unit (Rectangular)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open scoped Topology

private theorem thermal : Sheet.Screen.Uniform :=
  Sheet.Screen.uniform Current.bounded_twist (Guard.Transfer.bound Current.bounded_twist)

variable {t : ℕ → Length.Band} {S : LatticeFamily} {z a : ℕ → Spacing}
    {μ : FieldLaw 2} {b : ℕ → Cut} {δ : ℝ} {D E : Set (Point 2)}
    {B : ℕ → Set Site} (hS : IsRawField S) (h : Reheat.Realization S t a z μ)

section

variable {e : ℕ → Site × Site} {u v : Point 2} (hD : IsOpen D) (hb : Generates D μ b)
    (hw : ∀ j, u j < v j)
    (hu : Tendsto (fun i => location (a i) (e i).1) atTop (𝓝 u))
    (hv : Tendsto (fun i => location (a i) (e i).2) atTop (𝓝 v))
    (hδ : 0 < δ)

include hS h hD hb hw hu hv hδ

theorem inner (ht : Recovery.Block.Placement.thin u v δ ⊆ D)
    (hs : D ⊆ Recovery.Block.Placement.inside u v)
    (hg : ∀ᶠ i in atTop, ∀ x ∈ (rect (e i) : Set Site), ∀ y ∈ B i,
      δ ≤ (a i).val * ‖x-y‖) :
    One (fun i => (rect (e i) : Set Site)) B (fun i => XY.freeState (t i)) S z a b := by
  have hc : Contains D a (fun i => (rect (e i) : Set Site)) :=
    fun f hf => Recovery.Block.Placement.inner hu hv f ⟨hf.1,hf.2.trans hs⟩
  exact of_noisy hS h hD hc hb (Fit.noisy_inner thermal h hw hu hv hδ ht hg)

theorem outer (ht : Recovery.Block.Placement.border u v δ ⊆ D)
    (hs : D ⊆ Recovery.Block.Placement.outside u v)
    (hg : ∀ᶠ i in atTop, ∀ x ∈ (rect (e i) : Set Site)ᶜ, ∀ y ∈ B i,
      δ ≤ (a i).val * ‖x-y‖) :
    One (fun i => (rect (e i) : Set Site)ᶜ) B (fun i => XY.freeState (t i)) S z a b := by
  have hc : Contains D a (fun i => (rect (e i) : Set Site)ᶜ) :=
    fun f hf => Recovery.Block.Placement.outer hu hv f ⟨hf.1,hf.2.trans hs⟩
  exact of_noisy hS h hD hc hb (Fit.noisy_outer thermal h hw hu hv hδ ht hg)

end

variable (hD : Rectangular D) (hb : Generates D μ b)

include hS h hD hb

theorem rectangle (hδ : 0 < δ)
    (hg : ∀ᶠ i in atTop, ∀ x ∈ location (a i) ⁻¹' D, ∀ y ∈ B i,
      δ ≤ (a i).val * ‖x-y‖) :
    One (fun i => location (a i) ⁻¹' D) B (fun i => XY.freeState (t i)) S z a b ∧
      Gap (fun i => location (a i) ⁻¹' D) B := by
  have ho := hD.open_set
  obtain ⟨u,v,hw,rfl|rfl⟩ := hD
  · obtain ⟨e,hu,hv,he⟩ := Recovery.Block.Unit.inside h.fine u v
    simp only [he] at hg ⊢
    exact ⟨inner hS h ho hb hw hu hv hδ Set.inter_subset_left
      (Set.Subset.refl _) hg,Recovery.Block.Unit.gap_inner h.fine hw hu hv hδ hg⟩
  obtain ⟨e,hu,hv,he⟩ := Recovery.Block.Unit.outside h.fine u v
  simp only [he] at hg ⊢
  exact ⟨outer hS h ho hb hw hu hv hδ Set.inter_subset_left
    (Set.Subset.refl _) hg,Recovery.Block.Unit.gap_outer h.fine hw hu hv hδ hg⟩

theorem separated (hd : Disjoint (closure D) (closure E)) :
    One (fun i => location (a i) ⁻¹' D) (fun i => location (a i) ⁻¹' E) (fun i => XY.freeState (t i)) S z a b := by
  obtain ⟨δ,hδ,hg⟩ := hD.separated hd
  exact (rectangle hS h hD hb hδ
    (.of_forall fun i => Recovery.Block.Unit.physical hg (a i))).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Distance
