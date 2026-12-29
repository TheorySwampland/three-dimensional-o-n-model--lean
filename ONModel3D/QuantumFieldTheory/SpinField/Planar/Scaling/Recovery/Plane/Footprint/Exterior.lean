module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Localize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Selection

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

open Scaling.Equator.Contact
open Contact (collarRegion collarRegion_buffer collarRegion_open)

include hν hS ha hl hn

/-- Exterior localization for arbitrary exact planar readings on any
strictly increasing sequence. The margin is permitted to be arbitrarily small. -/
theorem limit {D E : Set ℂ} {e : ℝ}
    (he : 0 < e) (hE : IsOpen E) (h : Metric.thickening e D ⊆ E) :
    Outer.BufferedLimit r D E :=
  Footprint.Exterior.Selection.buffered r D E fun _ hu =>
    buffered r hν hS ha hl hn hu he hE h

/-- All six collar records have the outer weak-limit property. -/
theorem collar (P Q : Finset ℂ) {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∀ i : Fin 6, ∀ u > t, ∃ v ∈ Set.Ioo t u,
      Outer.BufferedLimit r (collarRegion P Q p q i v) (collarRegion P Q p q i u) := by
  intro i u hu
  obtain ⟨v,hv,hvu⟩ := exists_between hu
  obtain ⟨e,he,hs⟩ := collarRegion_buffer P Q hp hq hvu
  exact ⟨v,⟨hv,hvu⟩,limit r hν hS ha hl hn he (collarRegion_open P Q p q i u) (hs i)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior
end
