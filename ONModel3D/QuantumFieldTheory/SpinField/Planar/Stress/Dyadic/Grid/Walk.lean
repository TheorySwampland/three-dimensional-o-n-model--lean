module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Shift

/-! # A one-step change of the smooth cell weights -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology


open QFTInfra.Foundation

namespace Window

variable (W : Window) {k ℓ u : ℝ}

theorem lipschitz (x y : Point 2) : ‖W.value x - W.value y‖ ≤ W.bound * ‖x - y‖ := by
  have hd (v : Point 2) : ‖fderiv ℝ W.value v‖ ≤ W.bound := by
    by_cases h : v ∈ tsupport W.value
    · have hm := W.support h
      rw [Metric.mem_closedBall, dist_zero_right] at hm
      exact (W.exists_bound.choose_spec.2 v hm).2
    rw [fderiv_of_notMem_tsupport ℝ h, norm_zero]
    exact W.bound_pos.le
  exact (convex_univ : Convex ℝ (Set.univ : Set (Point 2))).norm_image_sub_le_of_norm_fderiv_le
    (fun v _ => W.smooth.differentiable (by simp) v) (fun v _ => hd v)
    (Set.mem_univ y) (Set.mem_univ x)

theorem weight_margin {ν : Law} {g : SpinGroup 3} {z : Point 2} {x : Site}
    (hk : 4 ≤ k) (hℓ : 4 ≤ ℓ) (hw : W.weight ν k ℓ g u z none x ≠ 0) :
    ‖embed x - z‖ ≤ (ℓ - 1) / 2 := by
  have hp : 0 < k := by linarith
  have hq : 0 < ℓ := by linarith
  by_contra! h
  apply hw
  rw [weight]
  refine mul_eq_zero_of_right _ (setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_)
  by_contra he
  have hy := W.profile_support k none g he
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ k / ℓ),
    div_mul_eq_mul_div, div_le_iff₀ hq, one_mul] at hy
  rw [Response.Cell.cube, Metric.mem_closedBall, dist_zero_right] at ht
  have hn : ‖embed x - z‖ ≤ ‖embed x + t - z‖ + ‖t‖ := by
    have he' : embed x - z = embed x + t - z - t := by abel
    exact he' ▸ norm_sub_le _ _
  nlinarith [mul_le_mul_of_nonneg_right hk (norm_nonneg (embed x + t - z))]

private theorem displacement (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (g : SpinGroup 3)
    (x : Point 2) {u : Point 2} (hu : ‖u‖ ≤ 1) :
    ‖ℓ * (W.profile k none g ((k / ℓ) • (x - u)) - W.profile k none g ((k / ℓ) • x))‖ ≤
      W.bound * (2 * (k + 2)) := by
  have hW := W.bound_pos
  rw [norm_mul, Real.norm_of_nonneg (by linarith : 0 ≤ ℓ), profile, profile]
  refine (mul_le_mul_of_nonneg_left (W.lipschitz _ _) (by linarith : 0 ≤ ℓ)).trans ?_
  rw [← turn_sub, ← smul_sub, sub_right_comm, sub_self, zero_sub]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (turn_le _ _) hW.le) (by linarith : 0 ≤ ℓ)).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ k / ℓ), norm_neg]
  calc
    _ = W.bound * (2 * k) * ‖u‖ := by field_simp
    _ ≤ W.bound * (2 * k) := mul_le_of_le_one_right (by positivity) hu
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hW.le

theorem weight_step (ν : Law) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (g : SpinGroup 3)
    (hu : u ≤ 2) (z : Point 2) {v : Point 2} (hv : ‖v‖ ≤ 1) (x : Site) :
    |ℓ * (W.weight ν k ℓ g u (z + v) none x - W.weight ν k ℓ g u z none x)| ≤
      W.price k * normalization ν ℓ := by
  let f := fun y t : Point 2 => W.profile k none g ((k / ℓ) • (embed x + t - y))
  have hi (y) : IntegrableOn (f y) Response.Cell.cube := by
    have hc : Continuous (f y) :=
      (W.continuous_profile k none).comp (continuous_const.prodMk
        (((continuous_const.add continuous_id).sub continuous_const).const_smul (k / ℓ)))
    exact hc.continuousOn.integrableOn_compact Response.Cell.compact_cube
  have hb (t : Point 2) : ‖ℓ * (f (z + v) t - f z t)‖ ≤ W.bound * (2 * (k + 2)) := by
    unfold f
    rw [← sub_sub]
    exact W.displacement hk hℓ g _ hv
  have ht := norm_setIntegral_le_of_norm_le_const_ae (μ := volume)
    Response.Cell.compact_cube.measure_lt_top (.of_forall hb)
  rw [Real.norm_eq_abs, Response.Cell.cube_mass, mul_one,
    integral_const_mul, integral_sub (hi _) (hi _)] at ht
  have hu' := Real.sqrt_le_iff.mpr ⟨(by norm_num : (0 : ℝ) ≤ 2), hu.trans (by norm_num)⟩
  have hn : 0 ≤ normalization ν ℓ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  rw [weight, weight, ← mul_sub, mul_left_comm ℓ, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ Real.sqrt u * Real.sqrt (k ^ 3) * normalization ν ℓ)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu' (Real.sqrt_nonneg _)) hn) ht
    (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold price
  ring

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
