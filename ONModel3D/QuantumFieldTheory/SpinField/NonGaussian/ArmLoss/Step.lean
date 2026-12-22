module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Record
import Mathlib.Tactic.Linarith

/-! The two single-arm comparisons of `ratio/arm.md` in dyadic logarithms.
Here x, b, t are log₂ X, log₂ τ and log₂ t, sampled at radii 2^j. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ArmLoss

open Budget

/-- The last dyadic shell contributes a fixed fraction. No comparison
with earlier shells is needed for this condition. -/
def Good (x : ℕ → ℝ) (δ : ℝ) (j : ℕ) : Prop :=
  0 < j ∧ x (j - 1) + δ ≤ x j

/-- In (3) only the outer endpoint needs a lower bound on its axial
two-point function. In (4) the threshold B may depend on the span M,
but the logarithmic loss C must be fixed first. -/
structure Step (x b t : ℕ → ℝ) (δ C : ℝ) : Prop where
  compare : ∀ j, Good x δ j → t j - b j ≤ C
  far : ∀ u v, u < v → Good x δ v → b u - t v ≤ (v : ℝ) - u + C
  near : ∀ M : ℕ, 0 < M → ∃ B : ℕ, ∀ u v, B ≤ u → u < v → v ≤ u + M →
    Good x δ u → Good x δ v → b u - t v ≤ C

/-- The order of the choices is δ, C, M, B. -/
def Steps (x b t : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 5/6 → ∃ C : ℝ, 0 ≤ C ∧ Step x b t δ C

variable {x : ℕ → ℝ} {δ p : ℝ} {n : ℕ}

/-- A record for any stronger tilt supplies the terminal shell. -/
theorem good_of_record (hr : IsRecord x p n) (hn : 0 < n) (hδ : δ ≤ p) :
    Good x δ n := by
  have hv := hr (n - 1) (Nat.sub_le _ _)
  rw [Nat.cast_sub hn, Nat.cast_one] at hv
  exact ⟨hn, by linarith only [hv, hδ]⟩

theorem Good.mono {q : ℝ} (h : Good x δ n) (hq : q ≤ δ) : Good x q n :=
  ⟨h.1, (add_le_add_right hq _).trans h.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ArmLoss
