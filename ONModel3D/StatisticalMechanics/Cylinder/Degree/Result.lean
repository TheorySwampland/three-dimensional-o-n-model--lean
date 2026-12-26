module

public import ONModel3D.StatisticalMechanics.Cylinder.Degree.Existence
public import ONModel3D.StatisticalMechanics.Cylinder.Degree.Reindex
public import ONModel3D.StatisticalMechanics.Cylinder.Degree.Trace
import Mathlib.Tactic

/-! Every equivariant copy at the first tensor degree is traceless. A
nonzero contraction would embed the type in a smaller tensor power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Degree

open Finset

variable {N d : ℕ+} {J : Type} {R : Action N d}

def Traceless [DecidableEq J] (x : Tensor N J) : Prop :=
  ∀ a b : J, a ≠ b → ∀ i : J → Fin N,
    ∑ k, x (Function.update (Function.update i a k) b k) = 0

theorem contract_zero (hR : IsType R) [Fintype J] [DecidableEq J]
    (hJ : Fintype.card J ≤ least hR) {F : Carrier d →ₗ[ℂ] Tensor N J}
    (he : ∀ g v, F (R g v) = rotate g (F v)) {a b : J} (hab : a ≠ b) :
    (contract N a b).comp F = 0 := by
  let T := (contract N a b).comp F
  have ht (g : GroupO N) (v : Carrier d) : T (R g v) = rotate g (T v) := by
    simp only [T,LinearMap.comp_apply,he,contract_rotate g hab]
  have hu : Fintype.card (Rest a b) < Fintype.card J :=
    Fintype.card_subtype_lt (x := a) (fun ha => ha.1 rfl)
  by_contra hT
  exact (hu.trans_le hJ).not_ge (least_le hR (occurs_card (injective hR ht hT) ht))

theorem traceless_of_minimal (hR : IsType R) [Fintype J] [DecidableEq J]
    (hJ : Fintype.card J ≤ least hR) {F : Carrier d →ₗ[ℂ] Tensor N J}
    (he : ∀ g v, F (R g v) = rotate g (F v)) (v : Carrier d) : Traceless (F v) := by
  intro a b hab i
  have hz : contract N a b (F v) = 0 :=
    DFunLike.congr_fun (contract_zero hR hJ he hab) v
  have heq := congrFun hz (restrict a b i)
  simpa only [contract_apply,fill_diagonal,Pi.zero_apply] using heq

theorem traceless (hR : IsType R)
    {F : Carrier d →ₗ[ℂ] Tensor N (Fin (least hR))}
    (he : ∀ g v, F (R g v) = rotate g (F v)) (v : Carrier d) : Traceless (F v) :=
  traceless_of_minimal hR (Fintype.card_fin _).le he v

theorem exists_embedding (hR : IsType R) :
    ∃ F : Carrier d →ₗ[ℂ] Tensor N (Fin (least hR)), Function.Injective F ∧
      (∀ g v, F (R g v) = rotate g (F v)) ∧ ∀ v, Traceless (F v) := by
  obtain ⟨F,hf,he⟩ := occurs_least hR
  exact ⟨F,hf,he,traceless hR he⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Degree
end
