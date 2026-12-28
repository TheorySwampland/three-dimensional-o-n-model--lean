module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Cube.Average.Projection

/-! Detection in a spatially invariant sector. The averaged orbit
stays in the original closed cyclic span because each group element
only changes the preparation index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Cube

open Critical MeasureTheory Thermal
open Selection.Threshold.Transport
open NonGaussian (betaChi)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Δ : ↥(clusterLaws ν S p) → ℝ} {σ : ↥(clusterLaws ν S p) → Crossing.Spectrum}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))
    {I : Type*} (u : ∀ x, I → H d x) (ρ : Element → I → I)

def averaged (x : ↥(clusterLaws ν S p)) (i : I) : H d x :=
  (48 : ℝ)⁻¹ • ∑ g, u x (ρ g i)

theorem averaged_eq (ha : ∀ x g i, act hν hS hp d x g (u x i) = u x (ρ g i))
    (x : ↥(clusterLaws ν S p)) (i : I) :
    averaged d u ρ x i = average hν hS hp d x (u x i) := by
  simp only [averaged, average_apply, ha]

theorem gram_averaged
    (hm : ∀ (n : ℕ) i j, Continuous (fun x => ⟪(step d x ^ n) (u x i),u x j⟫_ℝ))
    (n : ℕ) (i j : I) :
    Continuous (fun x => ⟪(step d x ^ n) (averaged d u ρ x i),averaged d u ρ x j⟫_ℝ) := by
  simp only [averaged, map_smul, map_sum, real_inner_smul_left, real_inner_smul_right,
    sum_inner, inner_sum]
  exact continuous_const.mul (continuous_finsetSum _ fun g _ =>
    continuous_const.mul (continuous_finsetSum _ fun k _ => hm n (ρ k i) (ρ g j)))

variable {C : ∀ x, Submodule ℝ (H d x)} {r : ℝ}

theorem cyclic_averaged (hc : ∀ x, Cut.cyclic (step d x) (u x) ≤ C x)
    (ha : ∀ x g i, act hν hS hp d x g (u x i) = u x (ρ g i)) (x : ↥(clusterLaws ν S p)) :
    Cut.cyclic (step d x) (averaged d u ρ x) ≤ C x ⊓ fixed hν hS hp d x := by
  refine le_inf (le_trans ?_ (hc x)) ?_
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨⟨n,i⟩,rfl⟩
    change (step d x ^ n) (averaged d u ρ x i) ∈ Cut.cyclic (step d x) (u x)
    rw [averaged, map_smul, map_sum]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ =>
      Cut.orbit_mem (step d x) (u x) (n,ρ g i))
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (fixed_closed hν hS hp d x)
    rintro _ ⟨⟨n,i⟩,rfl⟩
    change (step d x ^ n) (averaged d u ρ x i) ∈ fixed hν hS hp d x
    rw [averaged_eq hν hS hp d u ρ ha, ← average_power]
    exact average_mem hν hS hp d x _

theorem detects_averaged (hd : ∀ x, Cut.Detects (step d x) r (C x) (u x))
    (ha : ∀ x g i, act hν hS hp d x g (u x i) = u x (ρ g i)) (x : ↥(clusterLaws ν S p)) :
    Cut.Detects (step d x) r (C x ⊓ fixed hν hS hp d x) (averaged d u ρ x) := by
  intro w hw hw'
  apply hd x w ⟨hw.1.1,hw.2⟩
  intro i
  have hh := hw' i
  rwa [averaged_eq hν hS hp d u ρ ha, inner_average hν hS hp d x _ hw.1.2] at hh

/-- Passing to the cube sector preserves all three inputs to the
rank theorem, at any fixed heat eigenvalue. -/
theorem criteria
    (hm : ∀ (n : ℕ) i j, Continuous (fun x => ⟪(step d x ^ n) (u x i),u x j⟫_ℝ))
    (hc : ∀ x, Cut.cyclic (step d x) (u x) ≤ C x)
    (hd : ∀ x, Cut.Detects (step d x) r (C x) (u x))
    (ha : ∀ x g i, act hν hS hp d x g (u x i) = u x (ρ g i)) :
    (∀ (n : ℕ) i j, Continuous (fun x =>
      ⟪(step d x ^ n) (averaged d u ρ x i),averaged d u ρ x j⟫_ℝ)) ∧
    (∀ x, Cut.cyclic (step d x) (averaged d u ρ x) ≤ C x ⊓ fixed hν hS hp d x) ∧
    (∀ x, Cut.Detects (step d x) r (C x ⊓ fixed hν hS hp d x) (averaged d u ρ x)) :=
  ⟨gram_averaged d u ρ hm, cyclic_averaged hν hS hp d u ρ hc ha,
    detects_averaged hν hS hp d u ρ hd ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Cube
end
