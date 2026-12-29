module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Weak.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reduce.Transfer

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

abbrev observations (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (U : Ultrafilter ℕ) (A : ℕ → Set Site) : Submodule ℝ (Lp ℝ 2 μ.toMeasure) :=
  Weak.limits (embed r.field) U (fun i => view (r.mesh i) (A i))

omit [IsProbabilityMeasure ρ] in
theorem view_mono {i : ℕ} {A B : Set Site} (h : A ⊆ B) :
    view (r.mesh i) A ≤ view (r.mesh i) B := by
  refine lpMeas_mono _ (MeasurableSpace.comap_mono ?_)
  rw [Cell.information_eq,Cell.information_eq]
  exact CenterPlane.observed_mono h

omit [IsProbabilityMeasure ρ] in
theorem observations_mono {A B : ℕ → Set Site} (h : ∀ᶠ i in U, A i ⊆ B i) :
    observations r U A ≤ observations r U B :=
  Weak.limits_mono _ _ _ (h.mono fun _ hi => view_mono r hi)

include hν hS ha hl hn hu in
theorem plane {A : ℕ → Set Site} (h : ∀ᶠ i in U, ∀ x ∈ A i, x 0 = 0) :
    observations r U A ≤ record μ.toMeasure zeroRecord_le := by
  rintro y ⟨f,C,hb,hf,hw⟩
  refine Contact.weak (P := record μ.toMeasure zeroRecord_le)
    (Q := fun n => record ρ (pulled_le (r.mesh n) face_le))
    (r.germ_limit (J := ⟨zeroRecord,zeroRecord_le⟩) (r.plane hν hS ha hl hn))
    (k := id) (tendsto_id.mono_left hu) hb ?_ hw
  filter_upwards [h,hf] with i hi hfi
  refine lpMeas_mono ρ (MeasurableSpace.comap_mono
    (show Cell.information (A i) ≤ face from ?_)) hfi
  rw [Cell.information_eq]
  exact CenterPlane.observed_mono (fun _ hx => hi _ hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior
end
