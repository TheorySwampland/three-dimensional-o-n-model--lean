module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Piece
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Interior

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

open Set Grid
open Footprint.Exterior.Remote (cut cut_mono)

include hν hS ha hl hn hu in
/-- Arbitrary exterior readings can be cut to bounded squares before
passing to the closure of a specified set of magnetic vectors. -/
theorem truncate (D : Set ℂ) {T : Set (Lp ℝ 2 μ.toMeasure)}
    (hT : ∀ m, (observations r U (fun i => sites (a i) (cut D m)) : Set _) ⊆ T) :
    (observations r U (fun i => sites (a i) D) : Set _) ⊆ closure T := by
  let B (m i : ℕ) := sites (a i) (cut D m)
  have hm : Monotone fun m => observations r U (B m) := by
    intro j k hjk
    exact observations_mono r (.of_forall fun i => sites_mono _ (cut_mono D hjk))
  intro y hy
  apply Weak.close hm.directed_le hT
  refine compare r hν hS ha hl hn hu (fun i => sites (a i) D) B
    (fun _ i => sites (a i) D) (fun _ _ hx => (mem_sites.mp hx).1)
    (fun _ _ _ hx => (mem_sites.mp hx).1) (fun _ _ => Subset.rfl) ?_ hy
  intro N hN _ _ ε hε
  obtain ⟨m,hgap⟩ := Remote.gap hν ha D hN hε
  exact ⟨m,hgap.mono fun _ hi K hk _ => hi K hk⟩

/-- A single relatively compact open region works for every later
choice of diameter, including at the boundary of the finite cut. -/
theorem margin {D E : Set ℂ} (hD : Bornology.IsBounded D) (hE : IsOpen E)
    (h : closure D ⊆ E) :
    ∃ V : Set ℂ, IsOpen V ∧ IsCompact (closure V) ∧ closure V ⊆ E ∧
      ∃ η : ℝ, 0 < η ∧ Metric.thickening η D ⊆ V := by
  have hk := hD.isCompact_closure
  obtain ⟨V,ho,hc,hsub,hve⟩ := exists_open_inside hk hE h
  obtain ⟨η,hη,hfit⟩ := hk.exists_cthickening_subset_open ho hsub
  exact ⟨V,ho,hc,hve,η,hη,(Metric.thickening_subset_of_subset η subset_closure).trans
    ((subset_closure.trans (Metric.closure_thickening_subset_cthickening _ _)).trans hfit)⟩

theorem cut_closure {D E : Set ℂ} {e : ℝ} (he : 0 < e) (h : Metric.thickening e D ⊆ E)
    (m : ℕ) : closure (cut D m) ⊆ E := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx e he
  exact h (Metric.mem_thickening_iff.mpr ⟨y,hy.1,hxy⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior
end
