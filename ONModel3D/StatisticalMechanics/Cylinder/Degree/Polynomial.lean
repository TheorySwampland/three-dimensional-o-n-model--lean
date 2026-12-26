module

public import ONModel3D.StatisticalMechanics.Cylinder.Degree.Group
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic

/-! The real products of matrix entries form a multiplicative family.
Their span is dense because degree-one entries separate orthogonal matrices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Degree

open Finset

variable {N d : ℕ+} {J : Type} {R : Action N d}

variable {n m : ℕ}

def monomial (i j : Fin n → Fin N) : C(GroupO N,ℝ) where
  toFun g := ∏ a, g.val (i a) (j a)
  continuous_toFun := continuous_finsetProd _ fun _ _ => continuous_coordinate _ _

theorem monomial_apply (i j : Fin n → Fin N) (g : GroupO N) :
    monomial i j g = ∏ a, g.val (i a) (j a) := rfl

theorem ofReal_monomial (i j : Fin n → Fin N) (g : GroupO N) :
    (monomial i j g : ℂ) = entry g i j := by
  rw [monomial_apply,entry,Complex.ofReal_prod]

theorem monomial_mul (i j : Fin n → Fin N) (k l : Fin m → Fin N) :
    monomial i j * monomial k l = monomial (Fin.append i k) (Fin.append j l) := by
  ext g
  simp only [ContinuousMap.mul_apply,monomial_apply,Fin.prod_univ_add,Fin.append_left,Fin.append_right]

theorem monomial_single (i j : Fin N) (g : GroupO N) :
    monomial (fun _ : Fin 1 => i) (fun _ => j) g = g.val i j := by
  simp [monomial_apply]

def products (N : ℕ+) : Submonoid C(GroupO N,ℝ) where
  carrier := {f | ∃ n : ℕ, ∃ i j : Fin n → Fin N, f = monomial i j}
  mul_mem' := by
    rintro _ _ ⟨n,i,j,rfl⟩ ⟨m,k,l,rfl⟩
    exact ⟨n+m,_,_,monomial_mul i j k l⟩
  one_mem' := by
    exact ⟨0,isEmptyElim,isEmptyElim,by ext g; simp [monomial_apply]⟩

theorem separates (N : ℕ+) :
    (Algebra.adjoin ℝ (products N : Set C(GroupO N,ℝ))).SeparatesPoints := by
  intro g h hne
  obtain ⟨i,j,hij⟩ : ∃ i j, g.val i j ≠ h.val i j := by
    by_contra! hz
    exact hne (Subtype.ext (Matrix.ext hz))
  let f := monomial (fun _ : Fin 1 => i) (fun _ => j)
  have hf : f ∈ products N := ⟨1,_,_,rfl⟩
  exact ⟨f,⟨f,Algebra.subset_adjoin hf,rfl⟩,by simpa only [f,monomial_single] using hij⟩

theorem dense_products (N : ℕ+) :
    Dense (Submodule.span ℝ (products N : Set C(GroupO N,ℝ)) : Set C(GroupO N,ℝ)) := by
  rw [← (products N).closure_eq,← Algebra.adjoin_eq_span,Subalgebra.coe_toSubmodule]
  intro f
  exact ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints _ (separates N) f

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Degree
end
