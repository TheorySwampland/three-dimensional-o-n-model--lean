module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Ladder
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The five-coordinate rotation table

At weight two a raising step would have weight three and exceed the
Casimir. The two resulting identities, together with the commutators,
give the three rotations on five real components.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin

open Grading

variable {E : Type} [AddCommGroup E] [Module ℝ E] {B : Form E} {A : Action E}
    {x a b c e : E}

structure Axes (A : Action E) (x a b c e : E) : Prop where
  x₀ : A.T 0 x = a
  x₁ : A.T 1 x = b
  x₂ : A.T 2 x = c
  a₀ : A.T 0 a = e - x
  a₁ : A.T 1 a = (1/2 : ℝ) • c
  a₂ : A.T 2 a = b
  b₀ : A.T 0 b = (-1/2 : ℝ) • c
  b₁ : A.T 1 b = -x - e
  b₂ : A.T 2 b = -a
  c₀ : A.T 0 c = (2 : ℝ) • b
  c₁ : A.T 1 c = (-2 : ℝ) • a
  c₂ : A.T 2 c = (-4 : ℝ) • x
  e₀ : A.T 0 e = (-3 : ℝ) • a
  e₁ : A.T 1 e = (3 : ℝ) • b
  e₂ : A.T 2 e = 0

theorem highest (hb : A.Radial B) (h : A.Law) (hx : x ≠ 0)
    (hs : A.casimir x = (6:ℝ) • x)
    (ht : A.T 2 (A.T 2 x) = (-4:ℝ) • x) :
    A.T 0 (A.T 2 x) = (2:ℝ) • A.T 1 x ∧
    A.T 1 (A.T 2 x) = (-2:ℝ) • A.T 0 x := by
  have hp : A.Pair 6 2 x ((1/2:ℝ) • A.T 2 x) := by
    refine ⟨hs, ?_, ?_, ?_, .inl hx⟩
    · rw [← Action.casimirMap_apply, map_smul, Action.casimirMap_apply, h.casimir_T, hs, map_smul]
      module
    · module
    · rw [map_smul, ht]
      module
  obtain ⟨hu, hv⟩ := hp.top hb h (by norm_num)
  rw [map_smul] at hu hv
  constructor
  · linear_combination (norm := module) (2:ℝ) • hv
  · linear_combination (norm := module) (2:ℝ) • hu

theorem axes (hb : A.Radial B) (h : A.Law) (hx : x ≠ 0)
    (hs : A.casimir x = (6:ℝ) • x)
    (ht : A.T 2 (A.T 2 x) = (-4:ℝ) • x)
    (hm : A.T 0 (A.T 1 x) + A.T 1 (A.T 0 x) = 0) :
    Axes A x (A.T 0 x) (A.T 1 x) (A.T 2 x) (A.T 0 (A.T 0 x) + x) := by
  obtain ⟨h₀₂, h₁₂⟩ := highest hb h hx hs ht
  have hbr : A.T 0 (A.T 1 x) - A.T 1 (A.T 0 x) = -A.T 2 x := h.bracket 0 1 x
  have h₀₁ : A.T 0 (A.T 1 x) = (-1/2:ℝ) • A.T 2 x := by
    linear_combination (norm := module) (1/2:ℝ) • hm + (1/2:ℝ) • hbr
  have h₁₀ : A.T 1 (A.T 0 x) = (1/2:ℝ) • A.T 2 x := by
    linear_combination (norm := module) (1/2:ℝ) • hm - (1/2:ℝ) • hbr
  have h₂₀ : A.T 2 (A.T 0 x) = A.T 1 x := by
    rw [h.swap 0 2, h₀₂]
    simp only [Action.M, LinearMap.neg_apply]
    module
  have h₂₁ : A.T 2 (A.T 1 x) = -A.T 0 x := by
    rw [h.swap 1 2, h₁₂]
    simp only [Action.M]
    module
  have h₁₁ : A.T 1 (A.T 1 x) = -x - (A.T 0 (A.T 0 x) + x) := by
    rw [Action.casimir, Fin.sum_univ_three, ht] at hs
    linear_combination (norm := module) -hs
  refine ⟨rfl, rfl, rfl, (add_sub_cancel_right ..).symm, h₁₀, h₂₀, h₀₁, h₁₁, h₂₁,
    h₀₂, h₁₂, ht, ?_, ?_, ?_⟩
  · have he : A.T 0 (A.T 0 x) + x = -A.T 1 (A.T 1 x) - x := by
      rw [h₁₁]
      module
    rw [he, map_sub, map_neg, h.swap 1 0, h₀₁, map_smul, h₁₂]
    simp only [Action.M, LinearMap.neg_apply, h₂₁]
    module
  · rw [map_add, h.swap 0 1, h₁₀, map_smul, h₀₂]
    simp only [Action.M, h₂₀]
    module
  · rw [map_add, h.swap 0 2, h₂₀, h₀₁]
    simp only [Action.M, LinearMap.neg_apply, h₁₀]
    module

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin
end
