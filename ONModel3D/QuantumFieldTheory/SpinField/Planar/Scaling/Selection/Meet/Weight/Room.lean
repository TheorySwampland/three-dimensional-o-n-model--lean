module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Threshold
import Mathlib.Tactic.Linarith

/-! Separate the graph cutoff and the final actual depth by two
strictly different growth rates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight

open Asymptotics Real Filter Finset

variable {ι : Type*} {l : Filter ι} {a A : ι → ℝ} {n : ι → ℕ} {u t C : ℝ}

theorem start_mono (hC : 1 ≤ C) (h : t ≤ u) : start C t ≤ start C u :=
  Nat.ceil_mono (mul_le_mul_of_nonneg_left (add_le_add_right h _) (zero_le_one.trans hC))

/-- The actual graph threshold lies above each logarithmic cutoff.
At the same time the actual depth can accommodate every fixed linear
multiple of the threshold. -/
structure Room (l : Filter ι) (a A : ι → ℝ) (n : ι → ℕ) : Prop where
  graphs : ∀ B : ℕ, ∀ᶠ s in l, B * window a s ≤ A s
  depths : ∀ C ≥ (1:ℝ), ∀ᶠ s in l, start C (A s) ≤ n s

theorem Room.interior (h : Room l a A n) (D : ℕ) :
    ∀ᶠ s in l, depth a D s ≤ n s := by
  filter_upwards [h.graphs D, h.depths 1 le_rfl] with s h₁ h₂
  exact (Nat.ceil_mono (h₁.trans ((le_add_of_nonneg_left zero_le_one).trans_eq
    (one_mul _).symm))).trans h₂

theorem Room.of_little (ha : PositiveScale l a)
    (h₁ : window a =o[l] A) (h₂ : A =o[l] fun s => (n s : ℝ))
    (h₃ : ∀ᶠ s in l, 0 ≤ A s) : Room l a A n := by
  constructor
  · intro B
    have hh := h₁.const_mul_left (B:ℝ)
    filter_upwards [hh.bound zero_lt_one, h₃] with s he hs
    rw [one_mul, Real.norm_of_nonneg hs] at he
    exact (le_abs_self _).trans he
  intro C hC
  have hh := h₂.const_mul_left (2*C)
  filter_upwards [hh.bound zero_lt_one, h₃, h₁.bound zero_lt_one, ha.large] with s he hs hu hl
  rw [one_mul, Real.norm_of_nonneg hs] at hu
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)] at he
  have h₁ := hl.trans ((le_abs_self _).trans hu)
  refine Nat.ceil_le.mpr (le_trans ?_ ((le_abs_self _).trans he))
  linarith only [mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hC)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight
