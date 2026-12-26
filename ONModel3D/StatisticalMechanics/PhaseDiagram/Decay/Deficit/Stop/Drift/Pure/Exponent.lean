module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Pure.Operator

/-! The simultaneous operator costs of the pre-exponential terms and the
quadratic drift. See positive/companion.md (3), work/deficit.md, discrete remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair

open Finset Table.Partition Table.Partition.Series Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)

open scoped Classical

variable {V : Type} {P : Form V → ℝ → Prop} {D : Form V} {J : ℕ} {u θ : ℝ}

/-- Retain only pure nonconstant terms of order at most three. -/
def lowForm (D : Form V) : Form V := fun a b => cut Table.Partition.Pure (D a b)

def remainder (θ : ℝ) (D : Form V) : Form V :=
  scalar (θ^2/2) * lowForm (D^2) - scalar (θ^3/3) * lowForm (D^3)

/-- The exponent of the recentering factor, up to its ignored constant entry. -/
def exponent (θ : ℝ) (D : Form V) : Form V := remainder θ D - scalar θ * lowForm D

theorem lowForm_eq (h₀ : ∀ a b, D a b ∅ = 0) :
    lowForm D = firstThree true D + firstThree false D := by
  funext a b
  exact cut_eq (h₀ a b)

theorem lowForm_square (h₀ : ∀ a b, D a b ∅ = 0) :
    lowForm (D^2) = (piece true 1 D * piece true 1 D + piece true 1 D * piece true 2 D +
      piece true 2 D * piece true 1 D) + (piece false 1 D * piece false 1 D +
      piece false 1 D * piece false 2 D + piece false 2 D * piece false 1 D) := by
  funext a b
  simp only [lowForm,Pi.pow_apply]
  exact cut_square (h₀ a b)

theorem lowForm_cube (h₀ : ∀ a b, D a b ∅ = 0) :
    lowForm (D^3) = piece true 1 D * piece true 1 D * piece true 1 D +
      piece false 1 D * piece false 1 D * piece false 1 D := by
  funext a b
  simp only [lowForm,Pi.pow_apply]
  exact cut_cube (h₀ a b)

theorem exponent_empty (h₀ : ∀ a b, D a b ∅ = 0) (θ : ℝ) (a b : Entry V) :
    exponent θ D a b ∅ = 0 := by
  simp only [exponent,remainder,scalar,lowForm,Pi.sub_apply,Pi.mul_apply,
    Series.sub_apply,const_mul_apply,Pi.pow_apply]
  simp [cut,pow_succ,Series.mul_empty,h₀]

theorem expo_exponent (h₀ : ∀ a b, D a b ∅ = 0) (θ : ℝ) (a b : Entry V) :
    expo (exponent θ D a b) = factor Table.Partition.Pure θ (D a b) := by
  rw [expo_cut_loga (h₀ a b)]
  simp only [exponent,remainder,scalar,lowForm,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply]
  congr 1
  ring

namespace Price

variable (h : Price P D J u) (hD : Natural D) (h₀ : ∀ a b, D a b ∅ = 0) (hu : 0 ≤ u)

include h hD h₀ hu

theorem acts_low : Acts P (lowForm D) (6*u) := by
  have h₁ (s : Bool) : Acts P (firstThree s D) (u+u+u) :=
    h.plus (h.plus (h.piece_acts hD hu s 1 (by decide)) (h.piece_acts hD hu s 2 (by decide)))
      (h.piece_acts hD hu s 3 (by decide))
  rw [lowForm_eq h₀]
  exact h.grow (h.plus (h₁ true) (h₁ false)) (le_of_eq (by ring))

theorem acts_square : Acts P (lowForm (D^2)) (6*u^2) := by
  have h₁ (s : Bool) := h.piece_acts hD hu s 1 (by decide)
  have h₂ (s : Bool) := h.piece_acts hD hu s 2 (by decide)
  have h₃ (s : Bool) := h.plus (h.plus (times (h₁ s) (h₁ s)) (times (h₁ s) (h₂ s)))
    (times (h₂ s) (h₁ s))
  rw [lowForm_square h₀]
  exact h.grow (h.plus (h₃ true) (h₃ false)) (le_of_eq (by ring))

theorem acts_cube : Acts P (lowForm (D^3)) (2*u^3) := by
  have h₁ (s : Bool) := h.piece_acts hD hu s 1 (by decide)
  have h₂ (s : Bool) := times (times (h₁ s) (h₁ s)) (h₁ s)
  rw [lowForm_cube h₀]
  exact h.grow (h.plus (h₂ true) (h₂ false)) (le_of_eq (by ring))

theorem acts_remainder (hθ : |θ| ≤ 2) (hs : u ≤ 1) :
    Acts P (remainder θ D) (20*u^2) := by
  refine h.grow (h.minus (h.scaled _ (h.acts_square hD h₀ hu))
    (h.scaled _ (h.acts_cube hD h₀ hu))) ?_
  have h₁ : |θ^2/2| ≤ 2 := by
    rw [abs_div,abs_pow,abs_two]
    nlinarith [abs_nonneg θ]
  have h₂ : |θ^3/3| ≤ 3 := by
    rw [abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 3)]
    linarith [pow_le_pow_left₀ (abs_nonneg θ) hθ 3]
  refine (add_le_add (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 6*u^2))
    (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ 2*u^3))).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg u),sq_nonneg u]

theorem acts_exponent (hθ : |θ| ≤ 2) (hs : u ≤ 1) :
    Acts P (exponent θ D) (32*u) := by
  refine h.grow (h.minus (h.acts_remainder hD h₀ hu hθ hs)
    (h.scaled _ (h.acts_low hD h₀ hu))) ?_
  nlinarith

end Price

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair
end
