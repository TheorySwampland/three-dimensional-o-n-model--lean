module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Cube.Average.Criteria
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Gram

/-! Spatial averages of finite magnetic preparations have coefficients
independent of the cluster law. A single finite set of words supports
all the averages for a given finite list of preparations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Cube

open Critical MeasureTheory Thermal Stress.Insertion.Radial
open Selection.Threshold.Transport
open NonGaussian (betaChi)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Δ : ↥(clusterLaws ν S p) → ℝ} {σ : ↥(clusterLaws ν S p) → Crossing.Spectrum}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))
    {I : Type*} (w : I → Raw) (ρ : Element → I → I)

def averageRaw (i : I) : Raw := (48 : ℝ)⁻¹ • ∑ g, w (ρ g i)

theorem averaged_raw :
    averaged d (fun x i => lin (atom d x) (w i)) ρ =
      fun x i => lin (atom d x) (averageRaw w ρ i) := by
  funext x i
  simp only [averaged, averageRaw, map_smul, map_sum]

theorem averaged_finset (s : Finset I) :
    ∃ F : Finset Word, ∀ i ∈ s, ∀ x : ↥(clusterLaws ν S p),
      averaged d (fun y j => lin (atom d y) (w j)) ρ x i =
        ∑ a ∈ F, averageRaw w ρ i a • atom d x a := by
  classical
  refine ⟨s.biUnion (fun i => (averageRaw w ρ i).support), ?_⟩
  intro i hi x
  rw [averaged_raw]
  simp only [lin, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_subset (Finset.subset_biUnion_of_mem (fun j => (averageRaw w ρ j).support) hi) ?_
  intro a _ ha
  rw [Finsupp.notMem_support_iff.mp ha, zero_smul]

variable {C : ∀ x, Submodule ℝ (H d x)} {r : ℝ}

theorem criteria_raw
    (hc : ∀ x, Cut.cyclic (step d x) (fun i => lin (atom d x) (w i)) ≤ C x)
    (hd : ∀ x, Cut.Detects (step d x) r (C x) (fun i => lin (atom d x) (w i)))
    (ha : ∀ x g i, act hν hS hp d x g (lin (atom d x) (w i)) = lin (atom d x) (w (ρ g i))) :
    (∀ (n : ℕ) i j, Continuous (fun x =>
      ⟪(step d x ^ n) (lin (atom d x) (averageRaw w ρ i)),lin (atom d x) (averageRaw w ρ j)⟫_ℝ)) ∧
    (∀ x, Cut.cyclic (step d x) (fun i => lin (atom d x) (averageRaw w ρ i)) ≤
      C x ⊓ fixed hν hS hp d x) ∧
    (∀ x, Cut.Detects (step d x) r (C x ⊓ fixed hν hS hp d x)
      (fun i => lin (atom d x) (averageRaw w ρ i))) := by
  have h := criteria hν hS hp d (fun x i => lin (atom d x) (w i)) ρ
    (fun n i j => Radial.gram d hν hS hp n (w i) (w j)) hc hd ha
  rwa [averaged_raw] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Cube
end
