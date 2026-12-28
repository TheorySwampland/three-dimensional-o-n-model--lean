module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Cross

/-! # The product of three coordinate half turns at spin two

A common sign vector cannot have three negative signs by the Casimir.
With just one negative sign the other two squared rotations would sum
to minus five on that sector. Their only possible eigenvalues there
are zero and minus four. The two polynomial identities yield a direct
contradiction without diagonalizing either rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

namespace Coordinate

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {A : Action E} {V : Submodule ℝ E} {x : E} {i j : Fin 3}

def axial (A : Action E) (i : Fin 3) : Module.End ℝ E := rotor 4 (A.T i)

def square (A : Action E) (i : Fin 3) : Module.End ℝ E := (A.T i)^2

/-- The commuting axial identities used in the central product computation. -/
structure Table (A : Action E) (V : Submodule ℝ E) : Prop where
  closed : ∀ i y, y ∈ V → axial A i y ∈ V
  stable : ∀ i y, y ∈ V → square A i y ∈ V
  twice : ∀ i y, y ∈ V → axial A i (axial A i y) = y
  commute : ∀ i j y, y ∈ V → axial A i (axial A j y) = axial A j (axial A i y)
  shift : ∀ i j y, y ∈ V → axial A i (square A j y) = square A j (axial A i y)
  poly : ∀ i y, y ∈ V → Fifth (A.T i) y
  spin : ∀ y ∈ V, A.Spin 4 y

namespace Table

variable (h : Table A V)
include h

theorem casimir (hx : x ∈ V) :
    square A 0 x + square A 1 x + square A 2 x = (-6:ℝ) • x := by
  have he := h.spin x hx
  norm_num [Grading.Action.Spin, Grading.Action.casimir,Fin.sum_univ_three] at he
  change A.T 0 (A.T 0 x) + A.T 1 (A.T 1 x) + A.T 2 (A.T 2 x) = _
  linear_combination (norm := module) -he

theorem minus (hx : x ∈ V) (he : axial A i x = -x) : square A i x = -x :=
  half_negative (h.poly i x hx) he

theorem plus (hx : x ∈ V) (he : axial A i x = x) :
    square A i (square A i x) = (-4:ℝ) • square A i x := by
  have hv := congrArg (A.T i) (half_positive (h.poly i x hx) he)
  rw [map_smul] at hv
  exact hv

theorem one_minus (hx : x ∈ V) {i j k : Fin 3}
    (hc : ∀ y ∈ V, square A i y + square A j y + square A k y = (-6:ℝ) • y)
    (hi : axial A i x = -x) (hj : axial A j x = x) (hk : axial A k x = x) :
    x = 0 := by
  let P := square A j
  let Q := square A k
  have hp : P (P x) = (-4:ℝ) • P x := h.plus hx hj
  have hq : Q (Q x) = (-4:ℝ) • Q x := h.plus hx hk
  have he : P x + Q x = (-5:ℝ) • x := by
    have hh := hc x hx
    rw [h.minus hx hi] at hh
    unfold P Q
    linear_combination (norm := module) hh
  have hm : axial A i (P x) = -P x := by
    unfold P
    rw [h.shift i j _ hx,hi,map_neg]
  have hf : Q (P x) = -P x := by
    have hh := hc (P x) (h.stable j _ hx)
    rw [h.minus (h.stable j _ hx) hm] at hh
    change -P x + P (P x) + Q (P x) = _ at hh
    rw [hp] at hh
    linear_combination (norm := module) hh
  have hg := congrArg Q he
  rw [map_add,map_smul,hf,hq] at hg
  have hs : Q x = P x := by linear_combination (norm := module) hg
  rw [hs] at he
  have hr := congrArg P he
  rw [map_add,map_smul,hp] at hr
  have hu : P x = 0 := by linear_combination (norm := module) -(1/3:ℝ) • hr
  rw [hu] at he
  linear_combination (norm := module) (1/5:ℝ) • he

def Single (A : Action E) (i : Fin 3) (x : E) : Prop :=
  axial A i x = x ∨ axial A i x = -x

def FixedByProduct (A : Action E) (x : E) : Prop :=
  axial A 0 (axial A 1 (axial A 2 x)) = x

theorem signs (hx : x ∈ V) (h₀ : Single A 0 x) (h₁ : Single A 1 x)
    (h₂ : Single A 2 x) : FixedByProduct A x := by
  have hc := fun y hy => h.casimir (x := y) hy
  have hc' (y : E) (hy : y ∈ V) :
      square A 2 y + square A 0 y + square A 1 y = (-6:ℝ) • y := by
    rw [add_assoc,add_comm (square A 2 y),hc _ hy]
  have hc'' (y : E) (hy : y ∈ V) :
      square A 1 y + square A 0 y + square A 2 y = (-6:ℝ) • y := by
    rw [add_comm (square A 1 y),hc _ hy]
  unfold FixedByProduct
  rcases h₀ with h₀|h₀ <;> rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;>
    simp only [h₀,h₁,h₂,map_neg,neg_neg]
  · rw [h.one_minus hx hc' h₂ h₀ h₁,neg_zero]
  · rw [h.one_minus hx hc'' h₁ h₀ h₂,neg_zero]
  · rw [h.one_minus hx hc h₀ h₁ h₂,neg_zero]
  · have hh := h.casimir hx
    rw [h.minus hx h₀,h.minus hx h₁,h.minus hx h₂] at hh
    linear_combination (norm := module) -(2/3:ℝ) • hh

theorem split (i : Fin 3) (hx : x ∈ V)
    (he : ∀ y ∈ V, Single A i y → (∀ k, Single A k x → Single A k y) → FixedByProduct A y) :
    FixedByProduct A x := by
  have hp : FixedByProduct A (x + axial A i x) := by
    refine he _ (V.add_mem hx (h.closed _ _ hx)) (.inl ?_) ?_
    · rw [map_add,h.twice _ _ hx,add_comm]
    · rintro k (hk|hk)
      · left
        rw [map_add,h.commute k i _ hx,hk]
      · right
        rw [map_add,h.commute k i _ hx,hk,map_neg,neg_add]
  have hm : FixedByProduct A (x - axial A i x) := by
    refine he _ (V.sub_mem hx (h.closed _ _ hx)) (.inr ?_) ?_
    · rw [map_sub,h.twice _ _ hx,neg_sub]
    · rintro k (hk|hk)
      · left
        rw [map_sub,h.commute k i _ hx,hk]
      · right
        rw [map_sub,h.commute k i _ hx,hk,map_neg]
        abel
  simp only [FixedByProduct,map_add,map_sub] at hp hm ⊢
  linear_combination (norm := module) (1/2:ℝ) • hp + (1/2:ℝ) • hm

theorem central (hx : x ∈ V) : axial A 0 (axial A 1 (axial A 2 x)) = x := by
  refine h.split 0 hx fun y hy h₀ _ => h.split 1 hy fun z hz h₁ hh =>
    h.split 2 hz fun w hw h₂ hk => ?_
  exact h.signs hw (hk _ (hh _ h₀)) (hk _ h₁) h₂

end Table

section Level

variable [FiniteDimensional ℝ V] {B : Form E}
    (h : A.Law) (hb : A.Radial B) (hv : ∀ i y, y ∈ V → A.T i y ∈ V)
    (hs : ∀ y ∈ V, A.Spin 4 y)
include h hb hv hs

theorem axial_action (i j : Fin 3) (hx : x ∈ V) :
    axial A i (A.T j x) =
      if i = j then A.T j (axial A i x) else -A.T j (axial A i x) := by
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl]
    exact rotor_commute _ _ _
  rw [ite_eq_right he]
  have hh := perpendicular h hb hv hs (by decide) (basis_unit i)
    (u := basis j) (by simp [basis_inner, he]) hx
  rw [along_basis,along_basis] at hh
  exact hh

theorem axial_shift (i j : Fin 3) (hx : x ∈ V) :
    axial A i (square A j x) = square A j (axial A i x) := by
  change axial A i (A.T j (A.T j x)) = A.T j (A.T j (axial A i x))
  rw [axial_action h hb hv hs i j (hv j x hx), axial_action h hb hv hs i j hx]
  split <;> simp

theorem table : Table A V := by
  have hs' (i : Fin 3) (y : E) (hy : y ∈ V) : square A i y ∈ V :=
    hv i _ (hv i y hy)
  refine ⟨fun i _ hy => rotor_mem (hv i) hy _,hs',?_,?_,fun i j _ hy =>
    axial_shift h hb hv hs i j hy,fun i _ hy => fifth h hb hv hy (hs _ hy) i,hs⟩
  · intro i y hy
    exact square_four (fifth h hb hv hy (hs y hy) i)
  · intro i j y hy
    have he (x : E) : axial A j x =
        x + (8/3:ℝ) • square A j x + (2/3:ℝ) • square A j (square A j x) := rfl
    rw [he, he (axial A i y), map_add, map_add, map_smul, map_smul,
      axial_shift h hb hv hs i j hy, axial_shift h hb hv hs i j (hs' j y hy),
      axial_shift h hb hv hs i j hy]

end Level
end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
