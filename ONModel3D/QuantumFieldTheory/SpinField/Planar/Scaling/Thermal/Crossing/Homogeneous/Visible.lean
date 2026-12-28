module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Homogeneous.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Deficit.Marginal

/-! A separated homogeneity test need only be carried out at
clusters with nonzero axial readings. The bound on the dimension
makes the test propagate to all clusters. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open Critical Critical.Interaction NonGaussian
open Equator.Rigid (line)

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {Δ : ℝ}

theorem all_visible (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hh : ∀ P ∈ clusterLaws ν S f, 0 < line P 1 →
      ∃ d : ℝ, d < 1 ∧ Homogeneous P d)
    (hQ : Q ∈ clusterLaws ν S f) : 0 < line Q 1 := by
  refine all_positive_of_visible hν hS hf ?_ hQ
  intro P hP hp
  obtain ⟨d,hd,h⟩ := hh P hP hp
  exact h.step hd hp

/-- The test uses only separated point values. Both the exponent
and all mixed moments of overlapping probes are then fixed. -/
theorem scales_of_homogeneous (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hh : ∀ P ∈ clusterLaws ν S f, 0 < line P 1 →
      ∃ d : ℝ, d < 1 ∧ Homogeneous P d)
    (hQ : Q ∈ clusterLaws ν S f) (h : Homogeneous Q Δ) (hd : Δ < 3/2) :
    Scales Q Δ :=
  h.scales hν hS hf hQ hd fun _ => all_visible hν hS hf hh

theorem interacting_scales (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (ht : Current.BoundedTwist)
    (hh : ∀ P ∈ clusterLaws ν S f, HasNonGaussianMarginal P →
      ∃ d : ℝ, d < 1 ∧ Homogeneous P d)
    (hQ : Q ∈ clusterLaws ν S f) :
    HasNonGaussianMarginal Q ∧ ∃ Δ : ℝ, Δ < 1 ∧ Scales Q Δ := by
  have hv (P) (hP : P ∈ clusterLaws ν S f) (hp : 0 < line P 1) :=
    hh P hP (strict_of_axis hν hS hf ht hP hp).1
  have hm := (strict_of_axis hν hS hf ht hQ (all_visible hν hS hf hv hQ)).1
  obtain ⟨d,hd,h⟩ := hh Q hQ hm
  exact ⟨hm,d,hd,scales_of_homogeneous hν hS hf hv hQ h (by linarith only [hd])⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
