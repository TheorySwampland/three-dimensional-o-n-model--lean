module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Smoothing.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Cell.Support
import ONModel3D.QuantumFieldTheory.SpinField.Critical.WindowCovariance

/-! Finite expansions of the two magnetic measurements. Their site
coefficients have uniformly bounded total variation, and the centers
remain inside the original support margins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Local

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open ContactGrid QFTInfra.CFT
open Critical.Interaction hiding radius
open NonGaussian
open Smoothing Metric


variable {f : RealTest} {b : Spacing} {r δ : ℝ}

theorem sampled_support (hf : HasCompactSupport ⇑f) (hd : b.val + 7 * |r| ≤ δ) :
    tsupport ⇑(sampled b f hf r) ⊆ cthickening δ (tsupport ⇑f) := by
  have hs := Cell.average_support (Smoothing.test f hf r) b.val
  rw [abs_of_pos b.property] at hs
  exact hs.trans ((cthickening_subset_of_subset _ (convolve_support f r)).trans
    ((cthickening_cthickening_subset b.property.le (by positivity) _).trans
      (cthickening_mono hd _)))

def coeff (b : Spacing) (f : RealTest) (hf : HasCompactSupport ⇑f) (r : ℝ)
    (x : Site) : ℝ :=
  b.val ^ 3 * sampled b f hf r (position b x)

theorem coeff_bound (hf : HasCompactSupport ⇑f) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ r : ℝ, |r| ≤ 1 →
      ∀ s : Finset Site, ∑ x ∈ s, |coeff (mesh n) f hf r x| ≤ C := by
  obtain ⟨g, _, hdom⟩ := sampled_majorant f hf
  obtain ⟨C, hC⟩ := (Critical.tendsto_gridMass mesh_vanishing g).bddAbove_range
  refine ⟨|C| + 1, by positivity, ?_⟩
  filter_upwards [mesh_vanishing.eventually (gt_mem_nhds one_pos)] with n hn r hr s
  let q := fun x => (mesh n).val ^ 3 * g (position (mesh n) x)
  have he (x : Site) : |coeff (mesh n) f hf r x| ≤ q x := by
    rw [coeff, abs_mul, abs_of_pos (pow_pos (mesh n).property _)]
    exact mul_le_mul_of_nonneg_left (hdom (mesh n) hn.le r hr _).1
      (pow_nonneg (mesh n).property.le _)
  have hq : HasSum q (gridMass (mesh n) g) := gridMass_hasSum _ _
  refine (Finset.sum_le_sum (fun x _ => he x)).trans ?_
  refine (hq.summable.sum_le_tsum s (fun x _ => (abs_nonneg _).trans (he x))).trans ?_
  rw [hq.tsum_eq]
  exact ((hC (Set.mem_range_self n)).trans (le_abs_self C)).trans
    (le_add_of_nonneg_right zero_le_one)

/-- The exact set of sites receiving a nonzero coefficient. -/
def sites (b : Spacing) (f : RealTest) (hf : HasCompactSupport ⇑f) (r : ℝ) : Finset Site := by
  classical
  exact (finite_position_support b (sampled_compact b f hf r)).toFinset

theorem sites_mem (hf : HasCompactSupport ⇑f) (hd : b.val + 7 * |r| ≤ δ) {x : Site}
    (hx : x ∈ sites b f hf r) : position b x ∈ cthickening δ (tsupport ⇑f) := by
  classical
  exact sampled_support hf hd (subset_tsupport _
    ((finite_position_support b (sampled_compact b f hf r)).mem_toFinset.mp hx))

theorem read_eq (z : Spacing → Spacing) (b : Spacing) (f : RealTest)
    (hf : HasCompactSupport ⇑f) (r : ℝ) (σ : SpinConfiguration 2) :
    read z b f hf r σ = ∑ x ∈ sites b f hf r,
      coeff b f hf r x * ((z b).val * (σ x).val 0) := by
  classical
  have h (x : Site) (hx : x ∉ sites b f hf r) : sampled b f hf r (position b x) = 0 :=
    by_contra fun hz => hx
      ((finite_position_support b (sampled_compact b f hf r)).mem_toFinset.mpr hz)
  simp only [coeff, mul_assoc]
  refine tsum_eq_sum ?_
  intro x hx
  change b.val ^ 3 * (sampled b f hf r (position b x) * _) = 0
  rw [h x hx, zero_mul, mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Local
end
