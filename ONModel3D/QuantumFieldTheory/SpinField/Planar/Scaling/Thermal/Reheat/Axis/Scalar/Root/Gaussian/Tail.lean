module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Approx
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! Summable errors between consecutive Gibbs projections bound every
second-moment tail of the local stress reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian

open MeasureTheory StatisticalMechanics.PhaseDiagram

local notation "Ω" => SpinConfiguration 2

theorem telescope_sub_two (d : Length.Band) (D : Finset Site) (W : ℕ → Ω → ℝ)
    (hw : ∀ m, Continuous (W m)) {m n : ℕ} (h : m ≤ n) {u : ℕ → ℝ} {B : ℝ}
    (hg : ∀ j ∈ Finset.Ico m n,
      lpNorm (Contact.project d D (W (j+1)-W j)) 2 (XY.freeState d).toMeasure ≤ B * u j) :
    lpNorm (Contact.project d D (W n) - Contact.project d D (W m)) 2
      (XY.freeState d).toMeasure ≤ B * ∑ j ∈ Finset.Ico m n, u j := by
  let F (j : ℕ) := Contact.project d D (W j)
  let μ := (XY.freeState d).toMeasure
  have hc (j : ℕ) : Continuous (F j) := Contact.project_continuous d D (hw j)
  have hi (j : ℕ) : MemLp (F (j+1)-F j) 2 μ :=
    ((hc (j+1)).sub (hc j)).memLp_of_hasCompactSupport (.of_compactSpace _)
  have he (j : ℕ) (hj : j ∈ Finset.Ico m n) : lpNorm (F (j+1)-F j) 2 μ ≤ B * u j := by
    simpa only [project_sub d D (hw (j+1)) (hw j)] using hg j hj
  change lpNorm (F n - F m) 2 μ ≤ _
  rw [← Finset.sum_Ico_sub F h,Finset.mul_sum]
  exact (lpNorm_sum_le (fun j _ => hi j) (by norm_num)).trans (Finset.sum_le_sum he)

theorem telescope_two (d : Length.Band) (D : Finset Site) (W : ℕ → Ω → ℝ)
    (hw : ∀ m, Continuous (W m)) {m n : ℕ} (h : m ≤ n)
    {u : ℕ → ℝ} (hu : Summable u) (hn : ∀ j, 0 ≤ u j)
    {B : ℝ} (hb : 0 ≤ B)
    (hg : ∀ j ∈ Finset.Ico m n,
      lpNorm (Contact.project d D (W (j+1)-W j)) 2 (XY.freeState d).toMeasure ≤ B * u j) :
    lpNorm (Contact.project d D (W n)) 2 (XY.freeState d).toMeasure ≤
      lpNorm (W m) 2 (XY.freeState d).toMeasure + B * ∑' j, u j := by
  have hm : MemLp (Contact.project d D (W m)) 2 (XY.freeState d).toMeasure :=
    (Contact.project_continuous d D (hw m)).memLp_of_hasCompactSupport (.of_compactSpace _)
  refine (lpNorm_le_lpNorm_add_lpNorm_sub' (f := Contact.project d D (W n)) hm
    (by norm_num)).trans (add_le_add (project_two d D (hw m)) ?_)
  exact (telescope_sub_two d D W hw h hg).trans
    (mul_le_mul_of_nonneg_left (hu.sum_le_tsum (Finset.Ico m n) (fun j _ => hn j)) hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian
