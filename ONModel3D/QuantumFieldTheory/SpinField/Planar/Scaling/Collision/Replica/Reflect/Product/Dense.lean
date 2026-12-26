module

public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma

/-! Continuous separated products span a dense subalgebra on a compact
Hausdorff square, by the real Stone–Weierstrass theorem. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect.Product

variable {X : Type*} [TopologicalSpace X]

private def sums (X : Type*) [TopologicalSpace X] : Subalgebra ℝ C(X × X,ℝ) where
  carrier := {F | ∃ (I : Type) (_ : Fintype I) (f g : I → C(X,ℝ)),
    ∀ z, F z = ∑ i, f i z.1 * g i z.2}
  algebraMap_mem' c := by
    refine ⟨Unit,inferInstance,fun _ => ContinuousMap.const X c,fun _ => 1,fun z => ?_⟩
    rw [Fintype.sum_unique,ContinuousMap.one_apply,mul_one]
    rfl
  add_mem' := by
    rintro A B ⟨I,hI,f,g,h⟩ ⟨J,hJ,u,v,k⟩
    refine ⟨I ⊕ J,inferInstance,Sum.elim f u,Sum.elim g v,fun z => ?_⟩
    rw [ContinuousMap.add_apply,h,k,Fintype.sum_sum_type]
    rfl
  mul_mem' := by
    rintro A B ⟨I,hI,f,g,h⟩ ⟨J,hJ,u,v,k⟩
    refine ⟨I × J,inferInstance,fun ij => f ij.1 * u ij.2,fun ij => g ij.1 * v ij.2,
      fun z => ?_⟩
    rw [ContinuousMap.mul_apply,h,k,Fintype.sum_prod_type,Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _

variable [CompactSpace X] [T2Space X]

private theorem distinguishes {x y : X} (hne : x ≠ y) : ∃ f : C(X,ℝ), f x ≠ f y := by
  obtain ⟨f,hx,hy,_⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
    isClosed_singleton (Set.disjoint_singleton.mpr hne)
  refine ⟨f,?_⟩
  rw [hx (Set.mem_singleton x),hy (Set.mem_singleton y)]
  exact zero_ne_one

private theorem separates : (sums X).SeparatesPoints := by
  intro x y hxy
  by_cases h : x.1 = y.1
  · obtain ⟨g,hg⟩ := distinguishes (show x.2 ≠ y.2 from fun e => hxy (Prod.ext h e))
    refine ⟨_,⟨g.comp .snd,⟨Unit,inferInstance,fun _ => 1,fun _ => g,fun z => ?_⟩,rfl⟩,hg⟩
    rw [Fintype.sum_unique,ContinuousMap.one_apply,one_mul]
    rfl
  obtain ⟨f,hf⟩ := distinguishes h
  refine ⟨_,⟨f.comp .fst,⟨Unit,inferInstance,fun _ => f,fun _ => 1,fun z => ?_⟩,rfl⟩,hf⟩
  rw [Fintype.sum_unique,ContinuousMap.one_apply,mul_one]
  rfl

/-- Test a continuous inequality on arbitrary finite sums of products. -/
theorem extend (Q : C(X × X,ℝ) → ℝ) (hc : Continuous Q)
    (h : ∀ {I : Type} [Fintype I] (f g : I → C(X,ℝ)) (A : C(X × X,ℝ)),
      (∀ z, A z = ∑ i, f i z.1 * g i z.2) → 0 ≤ Q A) (F : C(X × X,ℝ)) :
    0 ≤ Q F := by
  have hd : Dense (sums X : Set C(X × X,ℝ)) := fun G =>
    ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints (sums X) separates G
  refine hd.induction (P := fun G => 0 ≤ Q G) ?_ (isClosed_le continuous_const hc) F
  rintro A ⟨I,hI,f,g,he⟩
  exact h f g A he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect.Product
end
