module

public import ONModel3D.StatisticalMechanics.Cylinder.Smoothing.Polynomial
public import ONModel3D.StatisticalMechanics.Cylinder.Restriction.Cyclic
import Mathlib.Tactic

/-! Every matrix coefficient formed with a vector in the range of the
average belongs to the same polynomial space, independently of the
dimension of the internal type. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Smoothing

open Restriction Character MeasureTheory Finset
open scoped InnerProductSpace

variable {N d : ℕ+} {R : Action N d} {n : ℕ} {κ : H N → ℝ}

def coefficient (hR : IsType R) (x : Carrier d) : Carrier d →ₗ[ℂ] C(H N, ℂ) where
  toFun v := ⟨fun h => ⟪x, R h.val v⟫_ℂ,
    continuous_const.inner ((hR.2.1 v).comp continuous_subtypeVal)⟩
  map_add' v w := by apply ContinuousMap.ext; intro h; simp only [map_add, inner_add_right, ContinuousMap.coe_mk,
    ContinuousMap.add_apply]
  map_smul' z v := by apply ContinuousMap.ext; intro h; simp only [map_smul, inner_smul_right, RingHom.id_apply,
    ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul]

theorem coefficient_apply (hR : IsType R) (x v : Carrier d) (h : H N) :
    coefficient hR x v h = ⟪x, R h.val v⟫_ℂ := rfl

theorem coefficient_le (hR : IsType R) (x v : Carrier d) :
    ‖coefficient hR x v‖ ≤ ‖x‖ * ‖v‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun h => ?_
  rw [coefficient_apply]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [hR.2.2])

theorem coefficient_average (hκ : Continuous κ) (hR : IsType R) (x v : Carrier d) (g : H N) :
    coefficient hR x (average κ R v) g =
      ∫ h : H N, (κ (g⁻¹*h) : ℂ) * coefficient hR x v h ∂haar (H N) := by
  let T := (innerSL ℂ x).comp (Rotor.act R g.val)
  have hc : Continuous (fun h : H N => (κ h : ℂ) • R h.val v) :=
    (Complex.continuous_ofReal.comp hκ).smul ((hR.2.1 v).comp continuous_subtypeVal)
  change T (average κ R v) = _
  rw [average_apply hκ hR, ← T.integral_comp_comm
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
  rw [← integral_mul_left_eq_self (fun h : H N => (κ (g⁻¹*h) : ℂ) * coefficient hR x v h) g]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  dsimp only
  rw [inv_mul_cancel_left, map_smul, coefficient_apply, Subgroup.coe_mul, map_mul R,
    mul_apply_eq_comp]
  rfl

theorem coefficient_expand (n : ℕ) (hR : IsType R) (x v : Carrier d) :
    coefficient hR x (average (kernel N n) R v) =
      ∑ p : Fin n → Index N,
        (∫ h, factor p h * coefficient hR x v h ∂haar (H N)) • monomial 1 p := by
  apply ContinuousMap.ext
  intro g
  rw [coefficient_average (continuous_kernel _ _) hR, ContinuousMap.sum_apply]
  simp_rw [kernel_product n g, sum_mul, mul_assoc, ContinuousMap.smul_apply, smul_eq_mul]
  rw [integral_finsetSum]
  · exact sum_congr rfl fun p _ => by rw [integral_const_mul, mul_comm]
  intro p _
  exact (continuous_const.mul ((factor p).continuous.mul
    (coefficient hR x v).continuous)).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem coefficient_mem (hR : IsType R) (x : Carrier d) {v : Carrier d}
    (hv : v ∈ LinearMap.range (average (kernel N n) R)) : coefficient hR x v ∈ space N n := by
  obtain ⟨w,rfl⟩ := hv
  rw [coefficient_expand]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (monomial_mem p)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Smoothing
end
