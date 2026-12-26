module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Oscillation
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit

/-! Dilating the mesh together with both physical points leaves their
cell indices unchanged. The scaling exponent of the separated kernel
therefore follows from the ratio of the two field units. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation
open scoped Topology

variable {ν : State} {z : UnitFn} {Δ : ℝ} {K : Shape}

theorem gridLimit_of_tendsto (h : Regular ν z Δ)
    (ht : ∀ x y : Point 2, x ≠ y → Tendsto (fun a => grid ν z a x y) atBot (𝓝 (K x y))) :
    GridLimit ν z K := by
  intro x y hxy a ha u v hu hv
  have hmesh := Ratio.tendsto_atBot_of_vanishing ha
  refine ((ht x y hxy).comp hmesh).congr_dist (Metric.tendsto_nhds.mpr fun ε hε => ?_)
  obtain ⟨δ, hδ, ho⟩ := h.oscillation x y hxy (half_pos hε)
  filter_upwards [hmesh.eventually ho, ha.eventually_le_const hδ, Metric.tendsto_nhds.mp hu _ hδ,
    Metric.tendsto_nhds.mp hv _ hδ] with j hj hδj huj hvj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, Real.dist_eq]
  exact (hj (cell (a j) x) (cell (a j) y) (u j) (v j)
    ((rounded_dist (a j) x).trans hδj) ((rounded_dist (a j) y).trans hδj)
    huj.le hvj.le).trans_lt (half_lt_self hε)

private theorem cell_dilation (r a : Spacing) (x : Point 2) :
    cell (Dilation.mesh r a) (r.val • x) = cell a x := by
  funext i
  simp only [Collision.cell, Pi.smul_apply, smul_eq_mul, Dilation.mesh,
    mul_div_mul_left _ _ r.property.ne']

theorem grid_dilation (h : Regular ν z Δ) (hk : GridLimit ν z K) (r : Spacing)
    {x y : Point 2} (hxy : x ≠ y) :
    K (r.val • x) (r.val • y) = K x y * r.val ^ (-2 * Δ) := by
  have hn : r.val • x ≠ r.val • y := fun e => hxy (smul_right_injective _ r.property.ne' e)
  have hl := (hk.tendsto_grid hn).comp (Dilation.tendsto_mesh r)
  have hu := (hk.tendsto_grid hxy).mul ((h.ratio r).pow 2)
  rw [← Real.rpow_mul_natCast r.property.le, Nat.cast_two, show -Δ * 2 = -2 * Δ by ring] at hu
  refine tendsto_nhds_unique_of_eventuallyEq hl hu (Eventually.of_forall fun a => ?_)
  change grid ν z (Dilation.mesh r a) (r.val • x) (r.val • y) =
    grid ν z a x y * ((z (Dilation.mesh r a)).val / (z a).val)^2
  rw [grid, grid, cell_dilation, cell_dilation, div_pow,
    mul_comm _ (_ / _), ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (z a).property.ne')]

theorem homogeneous (h : Regular ν z Δ) (hk : GridLimit ν z K) (hr : Heat.Radial K) :
    ∃ c : ℝ, ∀ x y : Point 2, x ≠ y → K x y = c * powerKernel Δ x y := by
  obtain ⟨k, _, he⟩ := hr
  let e : Point 2 := Pi.single 0 1
  have hn : e ≠ 0 := by
    intro hz
    simpa [e] using congrFun hz 0
  have hd (r : Spacing) : radius (r.val • e - 0) = r.val := by
    simp [radius, e, Pi.single_apply, mul_ite, Real.sqrt_sq r.property.le]
  refine ⟨K e 0, fun x y hxy => ?_⟩
  let r : Spacing := ⟨radius (x-y), radius_pos (sub_ne_zero.mpr hxy)⟩
  have ht := grid_dilation h hk r hn
  rw [smul_zero, he _ _ (smul_ne_zero r.property.ne' hn), hd] at ht
  rw [he x y hxy]
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat
