module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Newton.Ray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Newton.Profile

/-!
# A second pin field at the short-distance endpoint

The size of the pinning block is held fixed during each change of mesh.
Only the observation scale is changed. A single sequence tests every
integer radius and every reciprocal integer radius.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open Critical OrderedPhase MeasureTheory Filter QFTInfra.Foundation
open scoped Topology

namespace Newton

open StatisticalMechanics
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s q : ℕ → ℕ}
    {C : ℝ → ℝ} {a : ℝ}

/-- All thresholds for the finitely many radii on one row are
compatible with taking the new observation scale arbitrarily large. -/
theorem AxisLimit.row (h : AxisLimit ν s q C) (hq : Tendsto q atTop atTop)
    {t : ℝ} (ht : 0 < t) (k : ℕ) :
    ∃ j, k ≤ shrink t (q j) ∧ ∀ m ≤ k, ∀ b : Bool,
      dist (scaled ν (s j) (shrink t (q j)) (edge m b))
        (weighted C (edge m b * t)) < t := by
  refine ((shrink_grows hq ht |>.eventually_ge_atTop k).and ?_).exists
  refine (eventually_all_finite (Set.finite_Iic k)).mpr fun m _ =>
    eventually_all.mpr fun b => ?_
  exact Metric.tendsto_nhds.mp (h.scaled_row hq (edge_pos m b) ht) _ ht

theorem AxisLimit.diagonal (h : AxisLimit ν s q C) (hs : ∀ n, 1 ≤ s n)
    (hq : Tendsto q atTop atTop) (he : Tendsto (weighted C) (𝓝[>] 0) (𝓝 a)) :
    ∃ s' q' : ℕ → ℕ, (∀ n, 1 ≤ s' n) ∧ Tendsto q' atTop atTop ∧
      ∀ m b, Tendsto (fun n => scaled ν (s' n) (q' n) (edge m b)) atTop (𝓝 a) := by
  let t (n : ℕ) := 1 / ((n : ℝ) + 1)
  have ht (n) : 0 < t n := by unfold t; positivity
  have ht₀ : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose j hj hu using fun k => h.row hq (ht k) k
  refine ⟨fun k => s (j k), fun k => shrink (t k) (q (j k)), fun k => hs _,
    tendsto_atTop_mono hj tendsto_id, ?_⟩
  intro m b
  have h₀ : Tendsto (fun k => edge m b * t k) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [mul_zero] using ht₀.const_mul (edge m b),
      Eventually.of_forall fun k => mul_pos (edge_pos _ _) (ht k)⟩
  refine (he.comp h₀).congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ?_ ht₀)
  filter_upwards [eventually_ge_atTop m] with k hk
  rw [dist_comm]
  exact (hu k m hk b).le

end Newton

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
