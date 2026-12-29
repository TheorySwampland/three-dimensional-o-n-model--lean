module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Truncate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Window

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior

open Critical Scaling Filter MeasureTheory Strong
open NonGaussian (betaChi)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open StatisticalMechanics Transport
open UniqueCFT.Entropy.Kosaki (lpMeas_mono)
open Hole.Reduce (view)
open scoped Topology RealInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)

open Grid Set

variable {D E : Set ℂ}

include hν hS ha hl hn hu

/-- After a finite cut, keep the same open enlargement for all mesh
diameters. For each grid only the inset width varies with the test. -/
theorem localize (hD : Bornology.IsBounded D) (hE : IsOpen E) (h : closure D ⊆ E) :
    (observations r U (fun i => sites (a i) D) : Set _) ⊆ Contact.inside r E := by
  obtain ⟨V,ho,hc,hv,η,hη,hV⟩ := margin hD hE h
  intro y hy
  refine ⟨V,ho,hc,hv,fun δ hδ => ?_⟩
  obtain ⟨g,hg,hg'⟩ := exists_small hD hη hδ
  let B (w : Width g) (i : ℕ) := sites (a i) (patch g w.val)
  apply pieces_of_limits r hu g hg hV hg'
  refine compare r hν hS ha hl hn hu (fun i => sites (a i) D) B
    (fun w i => B w i ∪ sites (a i) D) (fun _ _ hx => (mem_sites.mp hx).1)
    (fun _ _ _ hx => (mem_sites.mp hx).1) (fun _ _ => subset_union_right) ?_ hy
  intro _ _ _ hs ε hε
  obtain ⟨w,hw,hgap⟩ :=
    ((show ∀ᶠ w : ℝ in 𝓝[>] 0, w ∈ Set.Ioo 0 (g.side / 2) from
      Ioo_mem_nhdsGT (half_pos g.side_pos)).and (Grid.gap hν ha hD g hs hε)).exists
  exact ⟨⟨w,hw⟩,hgap.mono fun _ hi K _ => hi K⟩

/-- A positive open margin localizes all weak observations, including
observations on unbounded planar sets. -/
theorem buffered {e : ℝ} (he : 0 < e) (hE : IsOpen E) (h : Metric.thickening e D ⊆ E) :
    (observations r U (fun i => sites (a i) D) : Set _) ⊆ closure (Contact.inside r E) :=
  truncate r hν hS ha hl hn hu D fun m =>
    localize r hν hS ha hl hn hu (Remote.cut_bounded D m) hE (cut_closure he h m)

theorem weak_mem {e : ℝ} (he : 0 < e) (hE : IsOpen E) (h : Metric.thickening e D ⊆ E) :
    observations r U (fun i => sites (a i) D) ≤ lpMeas ℝ ℝ (J μ E) 2 μ.toMeasure :=
  fun _ hy => Contact.inside_le r hν hS ha hl hn E (buffered r hν hS ha hl hn hu he hE h hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior
end
