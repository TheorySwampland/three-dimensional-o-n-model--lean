module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Flux.Triangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Bound

/-! Local estimates for a triangle contained in a ball. The same bound
applies to a Taylor coefficient and to its remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Flux

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Matrix


theorem abs_dot_le (x y : Point 2) : |x ⬝ᵥ y| ≤ 3 * ‖x‖ * ‖y‖ := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => show
      |x i * y i| ≤ ‖x‖ * ‖y‖ from by
        rw [abs_mul]
        exact mul_le_mul (Mesh.Chain.coord x i) (Mesh.Chain.coord y i)
          (abs_nonneg _) (norm_nonneg _))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (h.trans_eq ?_)
  simp [mul_assoc]

variable {x y z o : Point 2} {M r : ℝ}

theorem segment_le (hx : ‖x - o‖ ≤ r) (hy : ‖y - o‖ ≤ r) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ‖x + t • (y - x) - o‖ ≤ r := by
  rw [show x + t • (y - x) - o = (1 - t) • (x - o) + t • (y - o) by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
    Real.norm_of_nonneg ht.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hy ht.1)).trans_eq (by ring)

theorem point_le (hx : ‖x - o‖ ≤ r) (hy : ‖y - o‖ ≤ r) (hz : ‖z - o‖ ≤ r)
    {s t : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    ‖point x y z s t - o‖ ≤ r := by
  rw [point, show ray x y z t = y + t • (z - y) - x by unfold ray; abel]
  exact segment_le hx (segment_le hy hz ht) hs

theorem edge_le (hx : ‖x - o‖ ≤ r) (hy : ‖y - o‖ ≤ r) :
    ‖x - y‖ ≤ 2 * r := by
  rw [show x - y = x - o - (y - o) by abel, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add hx hy)

theorem integral_le {f : ℝ → ℝ} (hf : ∀ t ∈ Set.Icc 0 1, |f t| ≤ M) :
    |∫ s in (0 : ℝ)..1, f s| ≤ M := by
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) ?_).trans_eq
    (by rw [sub_zero, abs_one, mul_one])
  intro t ht
  rw [Real.norm_eq_abs]
  rw [Set.uIoc_of_le zero_le_one] at ht
  exact hf t (Set.Ioc_subset_Icc_self ht)

theorem triangle_le {v : Point 2 → Point 2} (hx : ‖x - o‖ ≤ r) (hy : ‖y - o‖ ≤ r)
    (hz : ‖z - o‖ ≤ r) (hv : ∀ p, ‖p - o‖ ≤ r → ‖v p‖ ≤ M) :
    |triangle v x y z| ≤ 24 * M * r ^ 2 := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hx
  have hm : 0 ≤ M := (norm_nonneg _).trans (hv x hx)
  refine integral_le fun s hs => integral_le fun t ht => ?_
  rw [abs_mul, abs_of_nonneg hs.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans ((abs_dot_le _ _).trans ?_)
  have hc := (Mesh.Chain.cross_bound (y - x) (z - x)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (edge_le hy hx) (by norm_num)) (edge_le hz hx)
      (norm_nonneg _) (by positivity))
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (hv _ (point_le hx hy hz hs ht))
    (by norm_num)) hc (norm_nonneg _) (by positivity)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Flux
end
