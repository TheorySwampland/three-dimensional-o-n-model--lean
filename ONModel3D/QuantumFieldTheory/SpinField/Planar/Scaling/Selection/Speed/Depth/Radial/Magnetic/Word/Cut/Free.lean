module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Wall
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Open legs form a commutative monoid algebra. A word functional
is an arbitrary linear reading on this algebra. No multiplicativity
is required of the moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Free

open Finset
open scoped Classical

variable {J δ α β κ : Type} [CommRing J]

abbrev Space (J δ : Type) [CommRing J] := AddMonoidAlgebra J (Multiset δ)

def token (J : Type) [CommRing J] (x : δ) : Space J δ :=
  AddMonoidAlgebra.single ({x} : Multiset δ) (1:J)

def functional (H : Multiset δ → J) : Space J δ →ₗ[J] J :=
  (Finsupp.linearCombination J H).comp (AddMonoidAlgebra.coeffLinearEquiv J).toLinearMap

theorem functional_single (H : Multiset δ → J) (w : Multiset δ) (u : J) :
    functional H (AddMonoidAlgebra.single w u) = u * H w := by
  change Finsupp.linearCombination J H (Finsupp.single w u) = _
  rw [Finsupp.linearCombination_single,smul_eq_mul]

theorem product (J : Type) [CommRing J] (x : α → δ) (w : Multiset α) :
    (w.map (token J ∘ x)).prod = AddMonoidAlgebra.single (w.map x) (1:J) := by
  induction w using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero,Multiset.prod_zero,Multiset.map_zero]
    rfl
  | cons i w h =>
    rw [Multiset.map_cons,Multiset.prod_cons,h,Function.comp_apply,token,
      AddMonoidAlgebra.single_mul_single,one_mul,Multiset.map_cons,Multiset.singleton_add]

theorem functional_product (H : Multiset δ → J) (x : α → δ) (w : Multiset α) :
    functional H (w.map (token J ∘ x)).prod = H (w.map x) := by
  rw [product,functional_single,one_mul]

theorem functional_finset (H : Multiset δ → J) (x : α → δ) (s : Finset α) :
    functional H (∏ i ∈ s, token J (x i)) = H (s.val.map x) :=
  functional_product H x s.val

def slot (L : Space J δ →ₗ[J] J) (x : α → δ) (g : β → J) : Slot α β → J
  | .inl w => L (w.map (token J ∘ x)).prod
  | .inr b => g b

theorem slot_word (H : Multiset δ → J) (x : α → δ) (g : β → J) (w : Multiset α) :
    slot (functional H) x g (.inl w) = H (w.map x) := functional_product H x w

def value (c : ℝ →+* J) (L : Space J δ →ₗ[J] J) (x : α → δ) (g : β → J)
    (P : Program α β) : Space J δ :=
  P.value ((algebraMap J (Space J δ)).comp c) (token J ∘ x)
    (algebraMap J _ ∘ slot L x g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Free
end
