module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Lift.Tensor
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Realize the square algebra on the physical Hilbert space using
only the product states and their Gram pairings. No measure on a
separate exterior space needs to be chosen. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Extension

open scoped RealInnerProductSpace
open Finsupp (linearCombination)
open ContinuousLinearMap (adjoint adjoint_inner_left)

variable {F G H : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace G] in
private theorem dense_products (W : F → G →L[ℝ] H)
    (htotal : ∀ z : H, (∀ f x, ⟪z,W f x⟫ = 0) → z = 0) :
    DenseRange (linearCombination ℝ (fun i : F × G => W i.1 i.2)) := by
  let V := linearCombination ℝ (fun i : F × G => W i.1 i.2)
  change Dense (V.range : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  refine eq_bot_iff.mpr fun z hz => ?_
  rw [Submodule.mem_bot]
  refine htotal z fun f x => ?_
  rw [real_inner_comm]
  exact hz (W f x) ⟨Finsupp.single (f,x) 1,by simp [V]⟩

theorem of_gram (W : F → G →L[ℝ] H) (k : F → F → ℝ)
    (hgram : ∀ f g x y, ⟪W f x,W g y⟫ = ⟪x,y⟫ * k f g)
    (htotal : ∀ z : H, (∀ f x, ⟪z,W f x⟫ = 0) → z = 0)
    (f₀ : F) (h₀ : k f₀ f₀ = 1) :
    ∃ B : Extension G H, B.base.toContinuousLinearMap = W f₀ ∧
      ∀ f, ProductState B.act (W f) := by
  classical
  let V := linearCombination ℝ (fun i : F × G => W i.1 i.2)
  let T (A : G →L[ℝ] G) := linearCombination ℝ (fun i : F × G => W i.1 (A i.2))
  let U (A : G →L[ℝ] G) := (T A).extendOfNorm V
  have hd : DenseRange V := dense_products W htotal
  have hU (A : G →L[ℝ] G) (p : F × G →₀ ℝ) : U A (V p) = T A p :=
    LinearMap.extendOfNorm_eq hd ⟨‖A‖,norm_on_products hgram A⟩ p
  have hw (f : F) (A : G →L[ℝ] G) (x : G) : U A (W f x) = W f (A x) := by
    simpa only [V,T,Finsupp.linearCombination_single,one_smul] using
      hU A (Finsupp.single (f,x) 1)
  have hb (x : G) : ‖W f₀ x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,hgram,h₀,mul_one]
  let L : G →ₗᵢ[ℝ] H := ⟨(W f₀).toLinearMap,hb⟩
  refine ⟨⟨U,fun A => LinearMap.opNorm_extendOfNorm_le hd (norm_nonneg A)
    (norm_on_products hgram A),?_,L,hw f₀,?_⟩,rfl,hw⟩
  · intro A
    have ha (f : F) (x : G) : adjoint (U A) (W f x) = W f (adjoint A x) := by
      apply sub_eq_zero.mp
      refine htotal _ fun g y => ?_
      rw [inner_sub_left,adjoint_inner_left,hw,hgram,hgram,adjoint_inner_left,sub_self]
    refine ContinuousLinearMap.ext fun z =>
      hd.induction_on (p := fun z => adjoint (U A) z = U (adjoint A) z) z
        (isClosed_eq (adjoint (U A)).continuous (U (adjoint A)).continuous) fun p => ?_
    simp only [V,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,ha,hw]
  apply (show Dense (Set.range V) from hd).mono
  rintro _ ⟨p,rfl⟩
  let e := (Fintype.equivFin ↥p.support).symm
  refine ⟨_,fun i => W (e i).val.1,fun i => p (e i).val • (e i).val.2,fun i => hw _,?_⟩
  simp only [V,Finsupp.linearCombination_apply,Finsupp.sum,map_smul]
  rw [← Finset.sum_attach,Finset.attach_eq_univ]
  exact (Equiv.sum_comp e (fun i => p i.val • W i.val.1 i.val.2)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Extension
