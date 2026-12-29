module

public import UniqueCFT.Conformal.FiniteChain.SupportSpace
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A self-adjoint operator commuting with an abelian algebra can be approximated
on a cyclic vector by self-adjoint elements of that algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Cyclic

open ContinuousLinearMap
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Support (orbit)
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev space (D : VonNeumannAlgebra H) (e : H) : ClosedSubmodule ℂ H := orbit D e

theorem mem_space (D : VonNeumannAlgebra H) (e x : H) :
    x ∈ space D e ↔ x ∈ closure (Set.range fun A : D => A.val e) := Iff.rfl

private theorem algebra_commutes {D : VonNeumannAlgebra H} (hD : D ≤ D.commutant)
    {A B : H →L[ℂ] H} (hA : A ∈ D) (hB : B ∈ D) : Commute A B :=
  VonNeumannAlgebra.mem_commutant_iff.mp (hD hB) A hA

private theorem norm_star_apply {A : H →L[ℂ] H} (h : Commute A (star A)) (e : H) :
    ‖(star A) e‖ = ‖A e‖ := by
  have hi : ⟪(star A) e,(star A) e⟫_ℂ = ⟪A e,A e⟫_ℂ := calc
    _ = ⟪e,A ((star A) e)⟫_ℂ := by
      simpa only [star_eq_adjoint] using A.adjoint_inner_left (A.adjoint e) e
    _ = ⟪e,(star A) (A e)⟫_ℂ := congrArg (inner ℂ e) (DFunLike.congr_fun h.eq e)
    _ = _ := by simpa only [star_eq_adjoint] using A.adjoint_inner_right e (A e)
  have hs := congrArg (RCLike.re (K := ℂ)) hi
  rw [inner_self_eq_norm_sq,inner_self_eq_norm_sq] at hs
  exact (le_of_sq_le_sq hs.le (norm_nonneg _)).antisymm (le_of_sq_le_sq hs.ge (norm_nonneg _))

private theorem selfAdjoint_orbit (D : VonNeumannAlgebra H) (hD : D ≤ D.commutant)
    {S : H →L[ℂ] H} (hS : S ∈ D.commutant) (hSa : IsSelfAdjoint S) {e : H}
    (he : S e ∈ space D e) :
    S e ∈ closure {x | ∃ B ∈ D, IsSelfAdjoint B ∧ B e = x} := by
  rw [mem_space, Metric.mem_closure_iff] at he
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨_,⟨A,rfl⟩,hA⟩ := he ε hε
  have hAn : ‖A.val e - S e‖ < ε := by rwa [dist_comm,dist_eq_norm] at hA
  have hAS : Commute A.val S := VonNeumannAlgebra.mem_commutant_iff.mp hS _ A.property
  have hSA : Commute S (star A.val) :=
    (VonNeumannAlgebra.mem_commutant_iff.mp hS _ (star_mem A.property)).symm
  have hnormal : Commute (A.val-S) (star (A.val-S)) := by
    rw [star_sub,hSa.star_eq]
    exact ((algebra_commutes hD A.property (star_mem A.property)).sub_right hAS).sub_left
      (hSA.sub_right (Commute.refl S))
  have heq := norm_star_apply hnormal e
  simp only [star_sub,hSa.star_eq,sub_apply] at heq
  let B : H →L[ℂ] H := (realPart A.val : H →L[ℂ] H)
  have hb : B = (2 : ℝ)⁻¹ • (A.val + star A.val) := realPart_apply_coe _
  have hB : B ∈ D := by
    rw [hb, ← Complex.coe_smul]
    exact D.toStarSubalgebra.smul_mem (add_mem A.property (star_mem A.property)) _
  refine ⟨B e,⟨B,hB,(realPart A.val).property,rfl⟩,?_⟩
  have hhalf : (2:ℝ)⁻¹ • S e + (2:ℝ)⁻¹ • S e = S e := by
    rw [← add_smul]
    norm_num
  have hdiff : B e-S e = (2:ℝ)⁻¹ • ((A.val e-S e) + ((star A.val) e-S e)) := by
    simp only [hb,smul_apply,add_apply,smul_add,smul_sub]
    nth_rw 1 [← hhalf]
    abel
  rw [dist_comm,dist_eq_norm,hdiff,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans_lt ?_
  rw [heq]
  linarith only [hAn]

theorem diagonal (D : VonNeumannAlgebra H) (hD : D ≤ D.commutant)
    {S T : H →L[ℂ] H} (hS : S ∈ D.commutant) (hT : T ∈ D.commutant)
    (hSa : IsSelfAdjoint S) (hTa : IsSelfAdjoint T) {e x : H}
    (he : S e ∈ space D e) (hx : x ∈ space D e) :
    (⟪S x,T x⟫_ℂ).im = 0 := by
  have hclosed : IsClosed {v : H | (⟪S v,T v⟫_ℂ).im = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  refine closure_minimal ?_ hclosed ((mem_space D e x).mp hx)
  rintro _ ⟨A,rfl⟩
  have hSA : S (A.val e) = A.val (S e) :=
    DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hS _ A.property).symm _
  change (⟪S (A.val e),T (A.val e)⟫_ℂ).im = 0
  rw [hSA]
  have hclosed' : IsClosed {v : H | (⟪A.val v,T (A.val e)⟫_ℂ).im = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  refine closure_minimal ?_ hclosed' (selfAdjoint_orbit D hD hS hSa he)
  rintro _ ⟨B,hB,hBa,rfl⟩
  have hab : A.val (B e) = B (A.val e) :=
    DFunLike.congr_fun (algebra_commutes hD A.property hB).eq _
  have hbt : IsSelfAdjoint (B*T) := by
    rw [isSelfAdjoint_iff,star_mul,hBa.star_eq,hTa.star_eq]
    exact (VonNeumannAlgebra.mem_commutant_iff.mp hT _ hB).symm
  change (⟪A.val (B e),T (A.val e)⟫_ℂ).im = 0
  rw [hab]
  exact (congrArg Complex.im (hBa.isSymmetric (A.val e) (T (A.val e)))).trans
    (hbt.isSymmetric.im_inner_self_apply (A.val e))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Cyclic
end
