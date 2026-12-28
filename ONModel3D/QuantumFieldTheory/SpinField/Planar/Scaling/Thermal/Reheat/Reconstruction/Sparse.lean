module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Join.Fixed

/-! An unbounded sequence of neutral orders tests the complete
inversion law. The positive dimension ensures that each added
opposite pair can be removed after taking the field limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction Filter QFTInfra.Foundation
open Length (Band)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Band}
  {m : ℕ} {Δ : ℝ} {V : Set (Point 2)}

namespace Reconstruction

theorem Sparse.bound (he : Sparse S P V) (h : Realization S b a z P)
    (hS : IsRawField S) (hs : Scales P Δ) (hΔ : 0 < Δ)
    (ho : IsOpen V) (hne : V.Nonempty) (hz : 0 ∉ V) (m : ℕ) :
    Join.Bound P Δ V (m+m) := by
  obtain ⟨k,hk,hk'⟩ := he m
  have hu := Join.Bound.of_ratios h hS hs hz hk'
  clear hk'
  induction hk with
  | refl => exact hu
  | @step k hk ih =>
    rw [show k + 1 + (k + 1) = k + k + 2 by omega] at hu
    exact ih (hu.drop h hS hs hΔ ho hne hz)

theorem Sparse.ratioTest (he : Sparse S P V) (h : Realization S b a z P)
    (hS : IsRawField S) (hs : Scales P Δ) (hΔ : 0 < Δ)
    (ho : IsOpen V) (hne : V.Nonempty) (hz : 0 ∉ V) : RatioTest S P V := by
  intro m _ X hi hx ε hε
  exact ⟨b,a,z,h,((he.bound h hS hs hΔ ho hne hz m).eventually h hS hs hz hi hx hε).frequently⟩

theorem RatioTest.sparse (he : RatioTest S P V) : Sparse S P V := by
  intro k
  exact ⟨max k 2,le_max_left _ _,he _ (le_max_right _ _)⟩

end Reconstruction

theorem Realization.conformal_of_sparse (h : Realization S b a z P)
    (hS : IsRawField S) (hs : Scales P Δ) (hΔ : 0 < Δ)
    (ho : IsOpen V) (hne : V.Nonempty) (hz : 0 ∉ V)
    (hv : Set.MapsTo UniqueCFT.Kelvin.inv V V) (he : Reconstruction.Sparse S P V) :
    Conformal (componentKernel P) Δ :=
  h.conformal_of_ratios hS hs ho hne hz hv (he.ratioTest h hS hs hΔ ho hne hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
