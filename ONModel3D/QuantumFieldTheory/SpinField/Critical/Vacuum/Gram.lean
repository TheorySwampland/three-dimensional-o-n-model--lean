module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! The separated Hilbert completion of one positive kernel.
This is the construction of UniqueCFT.Field.GNS.Space with the word
pairing supplied explicitly, so that the left word can carry conjugated
test functions as well as reversed internal labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open UniformSpace
open scoped InnerProductSpace ComplexConjugate

variable {X : Type*}

/-- The polynomial form before passing to the null quotient. -/
def gramForm (K : X → X → ℂ) (f g : X →₀ ℂ) : ℂ :=
  f.sum fun u c => g.sum fun v d => conj c * d * K u v

structure Gram (X : Type*) where
  pair : X → X → ℂ
  hermitian : ∀ u v, conj (pair v u) = pair u v
  positive : ∀ f, 0 ≤ (gramForm pair f f).re

namespace Gram

variable (K : Gram X)

def Polynomial (_K : Gram X) := X →₀ ℂ

instance : AddCommGroup K.Polynomial := inferInstanceAs (AddCommGroup (X →₀ ℂ))
instance : Module ℂ K.Polynomial := inferInstanceAs (Module ℂ (X →₀ ℂ))

def polynomial : (X →₀ ℂ) ≃ₗ[ℂ] K.Polynomial where
  toFun f := f
  invFun f := f
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance core : PreInnerProductSpace.Core ℂ K.Polynomial where
  inner f g := gramForm K.pair (K.polynomial.symm f) (K.polynomial.symm g)
  conj_inner_symm f g := by
    unfold gramForm
    rw [Finsupp.sum_comm]
    simp only [map_finsuppSum, map_mul, starRingEnd_self_apply, K.hermitian]
    simp only [mul_comm, mul_left_comm]
  re_inner_nonneg f := K.positive _
  add_left f g h := by
    rw [map_add]
    unfold gramForm
    rw [Finsupp.sum_add_index'] <;> simp [map_add, add_mul, Finsupp.sum_add]
  smul_left f g c := by
    rw [map_smul]
    unfold gramForm
    rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum, ← mul_assoc]

instance : SeminormedAddCommGroup K.Polynomial :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)

instance : InnerProductSpace ℂ K.Polynomial := InnerProductSpace.ofCore (core K)

abbrev Space := Completion K.Polynomial

def lift : (X →₀ ℂ) →ₗ[ℂ] K.Space :=
  (Completion.toComplL (S := ℂ)).toLinearMap.comp K.polynomial.toLinearMap

def vector (u : X) : K.Space := K.lift (.single u 1)

def domain : Submodule ℂ K.Space := LinearMap.range K.lift

theorem dense_lift : DenseRange K.lift :=
  Completion.denseRange_coe.comp K.polynomial.surjective.denseRange (Completion.continuous_coe _)

theorem dense_domain : Dense (K.domain : Set K.Space) := K.dense_lift

def ket (u : X) : K.domain := ⟨K.vector u, .single u 1, rfl⟩

@[simp] theorem ket_val (u : X) : (K.ket u).val = K.vector u := rfl

theorem inner_lift (f g : X →₀ ℂ) :
    ⟪K.lift f, K.lift g⟫_ℂ = gramForm K.pair f g :=
  Completion.inner_coe (K.polynomial f) (K.polynomial g)

@[simp] theorem inner_vector (u v : X) :
    ⟪K.vector u,K.vector v⟫_ℂ = K.pair u v := by
  rw [vector, vector, inner_lift, gramForm]
  simp [Finsupp.sum_single_index]

theorem lift_single (u : X) (a : ℂ) : K.lift (.single u a) = a • K.vector u := by
  rw [vector, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem domain_induction {P : K.domain → Prop} (h0 : P 0)
    (ha : ∀ x y, P x → P y → P (x+y)) (hs : ∀ c : ℂ, ∀ u, P (c • K.ket u))
    (x : K.domain) : P x := by
  obtain ⟨x,f,rfl⟩ := x
  change P (K.lift.rangeRestrict f)
  induction f using Finsupp.induction_linear with
  | zero => rwa [map_zero]
  | add f g hf hg => rw [map_add]; exact ha _ _ hf hg
  | single u c =>
    have he : K.lift.rangeRestrict (.single u c) = c • K.ket u := Subtype.ext (K.lift_single u c)
    exact he.symm ▸ hs c u

theorem span_vector : Submodule.span ℂ (Set.range K.vector) = K.domain := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    exact (K.ket u).property
  intro x hx
  exact K.domain_induction (P := fun y => y.val ∈ Submodule.span ℂ (Set.range K.vector))
    (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
    (fun c u => Submodule.smul_mem _ c (Submodule.subset_span ⟨u,rfl⟩)) ⟨x,hx⟩

theorem eq_of_vector_inner {x y : K.Space}
    (h : ∀ u, ⟪K.vector u,x⟫_ℂ = ⟪K.vector u,y⟫_ℂ) : x = y := by
  apply K.dense_lift.eq_of_inner_right ℂ
  intro f
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add,inner_add_left,hf,hg]
  | single u c => simp only [K.lift_single,inner_smul_left,h]

end Gram
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
