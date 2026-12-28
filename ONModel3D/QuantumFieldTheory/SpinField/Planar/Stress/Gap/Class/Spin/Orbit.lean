module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Eigen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Sector
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# A diagonal weight in the spin-two multiplet

In the shear type a single infinitesimal rotation gives a diagonal
difference. The negative face character and the first coordinate
character then constrain the same rotation polynomial with opposite
signs on its mixed term.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

variable {c : Part} {m : ℕ}

namespace Class.Spin

open Grading

variable {E : Type} [AddCommGroup E] [Module ℝ E] {L U : Submodule ℝ E}
    {H : ℝ → Form E} {B : Form E} {A : Action E} {x : E} {d : ℝ}
    {J : Tier.Space → Module.End ℝ E}

open Tier

/-- The only half-turn identities used on the sector. -/
structure Parity (A : Action E) (J : Tier.Space → Module.End ℝ E) (L : Submodule ℝ E) :
    Prop where
  closed : ∀ i x, x ∈ L → A.T i x ∈ L
  weight : ∀ x ∈ L, A.Spin 4 x
  axis : ∀ x ∈ L, Aligned J .shear x → ∀ i,
    J (basis i) x = -x → A.T i (A.T i x) = -x
  diagonal : ∀ x ∈ L, Aligned J .diagonal x →
    (A.T 0 + A.T 1) ((A.T 0 + A.T 1) x) = (-2 : ℝ) • x
  turn : ∀ i j x, J (basis i) (A.T j x) =
    if i = j then A.T j (J (basis i) x) else -A.T j (J (basis i) x)
  cross : ∀ x, J face (A.T 2 x) = -A.T 2 (J face x)

def pole (A : Action E) : Part → E → E
  | .diagonal => id
  | .shear => A.T 2

theorem sum_square (h : A.Spin 4 x) :
    A.T 0 (A.T 0 x) + A.T 1 (A.T 1 x) + A.T 2 (A.T 2 x) = (-6 : ℝ) • x := by
  unfold Action.Spin at h
  norm_num [Action.casimir, Fin.sum_univ_three] at h
  linear_combination (norm := module) -h

theorem Parity.shear_square (h : Parity A J L) (hx : x ∈ L) (ha : Aligned J .shear x) :
    A.T 2 (A.T 2 x) = (-4 : ℝ) • x := by
  have h₀ := h.axis _ hx ha 0 (by simpa only [sign, neg_one_smul] using ha.first)
  have h₁ := h.axis _ hx ha 1 (by simpa only [sign, neg_one_smul] using ha.second)
  have hs := sum_square (h.weight _ hx)
  rw [h₀, h₁] at hs
  linear_combination (norm := module) hs

theorem Parity.aligned_pole (h : Parity A J L) (hx : x ∈ L) (ha : Aligned J c x) :
    pole A c x ∈ L ∧ Aligned J .diagonal (pole A c x) := by
  cases c with
  | diagonal => exact ⟨hx, ha⟩
  | shear =>
    change A.T 2 x ∈ L ∧ Aligned J .diagonal (A.T 2 x)
    refine ⟨h.closed _ _ hx, ?_, ?_, ?_, ?_, ?_⟩
    · intro he
      have hs := h.shear_square hx ha
      rw [he, map_zero] at hs
      exact smul_ne_zero (by norm_num : (-4 : ℝ) ≠ 0) ha.ne hs.symm
    · simp [h.turn, ha.first, sign]
    · simp [h.turn, ha.second, sign]
    · simp [h.turn, ha.third]
    · simp [h.cross, ha.diagonal, sign]

theorem Parity.diagonal_square (h : Parity A J L) (hx : x ∈ L)
    (ha : Aligned J .diagonal x) :
    A.T 2 (A.T 2 x) = (-4 : ℝ) • x ∧ A.T 0 (A.T 1 x) + A.T 1 (A.T 0 x) = 0 := by
  have hf := h.diagonal _ hx ha
  simp only [LinearMap.add_apply, map_add] at hf
  have hg := congrArg (J (basis 0)) hf
  simp [map_add, map_smul, h.turn, ha.first, sign] at hg
  have hs := sum_square (h.weight _ hx)
  constructor
  · linear_combination (norm := module) hs - (1/2:ℝ) • hf - (1/2:ℝ) • hg
  · linear_combination (norm := module) (1/2:ℝ) • hf - (1/2:ℝ) • hg

end Class.Spin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
