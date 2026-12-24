module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.TransverseTable
public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Bound
import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Current
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.MaximalLimit

/-! The mean product of two current fields of compact tests is the contact
coefficient times the inner product of their tables minus the double sum of the twist
kernel. The contact coefficient does not depend on the direction of the bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.Critical (RealTest)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

/-- Cubic symmetry makes the contact coefficients of the three axes equal. -/
theorem contact_eq (hβ : 0 < β) (hν : IsPhase β ν) (T : SpinSpace N →L[ℝ] SpinSpace N)
    (i j : Fin 3) : Ward.contact β ν T T i = Ward.contact β ν T T j := by
  have h := Isotropy.contact_turn (β := β) (T := T) (π := Equiv.swap i j) (ε := fun _ => 1)
    (reflectionPositive_of_maximal hβ hν.stationary hν.gibbs hν.length) (fun _ => .inl rfl) j
  rwa [Equiv.swap_apply_right] at h

namespace Transverse

/-- The current field as a finite sum over the table of its test. -/
theorem currentField_eq_weight (r : Scale) {u : Fin 3 → RealTest} (hu : Compact u)
    (σ : SpinConfiguration N) : currentField β T r u σ =
      ∑ i, (weight r u hu i).sum fun x s => s * current β T i x σ := by
  rw [currentField, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.sum, tsum_eq_sum (s := (weight r u hu i).support) fun x hx => ?_, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [weight_apply, mul_assoc]
  · have h := Finsupp.notMem_support_iff.mp hx
    rw [weight_apply] at h
    rw [(mul_eq_zero.mp h).resolve_left (Real.rpow_pos_of_pos r.property _).ne', zero_mul]

/-- The second moment of a current field is controlled by the square sum of the table. -/
theorem integral_currentField_sq_le (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (r : Scale) {u : Fin 3 → RealTest} (hu : Compact u) :
    (∫ σ, currentField β T r u σ ^ 2 ∂ν.toMeasure) ≤ β * ‖T‖ ^ 2 * total (weight r u hu) := by
  classical
  let S : Finset Site := Finset.univ.biUnion fun i => (weight r u hu i).support
  have hS (i : Fin 3) : (weight r u hu i).support ⊆ S :=
    Finset.subset_biUnion_of_mem (fun i => (weight r u hu i).support) (Finset.mem_univ i)
  have h := Twist.integral_currents_sq_le hβ hν hT (S ×ˢ Finset.univ)
    fun p => weight r u hu p.2 p.1
  have h1 (σ : SpinConfiguration N) : ∑ p ∈ S ×ˢ (Finset.univ : Finset (Fin 3)),
      weight r u hu p.2 p.1 * current β T p.2 p.1 σ = currentField β T r u σ := by
    rw [Finset.sum_product_right, currentField_eq_weight r hu]
    refine Finset.sum_congr rfl fun i _ => (Finset.sum_subset (hS i) fun x _ hx => ?_).symm
    rw [Finsupp.notMem_support_iff.mp hx, zero_mul]
  have h2 : ∑ p ∈ S ×ˢ (Finset.univ : Finset (Fin 3)), weight r u hu p.2 p.1 ^ 2 =
      total (weight r u hu) := by
    rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun i _ => (Finset.sum_subset (hS i) fun x _ hx => ?_).symm
    rw [Finsupp.notMem_support_iff.mp hx, zero_pow two_ne_zero]
  simpa only [h1, h2] using h

/-- The mean product in terms of the contact coefficient and the twist kernel. -/
theorem integral_currentField_mul (hβ : 0 < β) (hν : IsPhase β ν) (r : Scale)
    {u v : Fin 3 → RealTest} (hu : Compact u) (hv : Compact v) :
    (∫ σ, currentField β T r u σ * currentField β T r v σ ∂ν.toMeasure) =
      Ward.contact β ν T T 0 * weightPair (weight r u hu) (weight r v hv) -
        twistPair β ν T (weight r u hu) (weight r v hv) := by
  set A := weight r u hu
  set B := weight r v hv
  have he (σ : SpinConfiguration N) : currentField β T r u σ * currentField β T r v σ =
      ∑ i, ∑ j, ∑ x ∈ (A i).support, ∑ y ∈ (B j).support,
        A i x * B j y * (current β T i x σ * current β T j y σ) := by
    rw [currentField_eq_weight r hu, currentField_eq_weight r hv, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_mul_mul_comm _ _ _ _
  have hi (i j : Fin 3) (x y : Site) : Integrable (fun σ => A i x * B j y *
      (current β T i x σ * current β T j y σ)) ν.toMeasure :=
    (Ward.integrable_currents i j x y).const_mul _
  simp only [he]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi i j x y, weightPair,
    twistPair, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun x _ =>
    integrable_finsetSum _ fun y _ => hi i j x y]
  have hj (j : Fin 3) : (∫ σ, ∑ x ∈ (A i).support, ∑ y ∈ (B j).support,
      A i x * B j y * (current β T i x σ * current β T j y σ) ∂ν.toMeasure) =
      (if j = i then Ward.contact β ν T T 0 * (A i).sum fun x s => s * B i x else 0) -
        (A i).sum fun x s => (B j).sum fun y t => s * t * twist β ν T T i j (y - x) := by
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi i j x y]
    have hx (x : Site) : (∫ σ, ∑ y ∈ (B j).support,
        A i x * B j y * (current β T i x σ * current β T j y σ) ∂ν.toMeasure) =
        (if j = i then Ward.contact β ν T T 0 * (A i x * B i x) else 0) -
          ∑ y ∈ (B j).support, A i x * B j y * twist β ν T T i j (y - x) := by
      rw [integral_finsetSum _ fun y _ => hi i j x y]
      have hy (y : Site) : (∫ σ, A i x * B j y * (current β T i x σ * current β T j y σ)
          ∂ν.toMeasure) = (if y = x then (if j = i then
            Ward.contact β ν T T 0 * (A i x * B i x) else 0) else 0) -
              A i x * B j y * twist β ν T T i j (y - x) := by
        rw [integral_const_mul, Ward.integral_currents hν.stationary, Ward.twist_eq,
          contact_eq hβ hν T i 0]
        by_cases h1 : y = x
        · by_cases h2 : j = i
          · subst h1 h2
            simp only [sub_self, and_self, ite_true]
            ring
          · simp only [h2, Ne.symm h2, false_and, ite_false, ite_self]
            ring
        · simp only [h1, sub_eq_zero, and_false, ite_false]
          ring
      simp only [hy, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_ite_eq' _ x]
      split_ifs with h1 h2 h2
      · rfl
      · rfl
      · subst h2
        rw [Finsupp.notMem_support_iff.mp h1, mul_zero, mul_zero]
      · rfl
    simp only [hx, Finset.sum_sub_distrib]
    congr 1
    split_ifs
    · rw [Finsupp.sum, Finset.mul_sum]
    · exact Finset.sum_const_zero
  simp only [hj, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Transverse

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
