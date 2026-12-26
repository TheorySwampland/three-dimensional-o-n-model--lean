module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent.Cost
import Mathlib.Tactic

/-! Both experiments use a common uniform bound on every displacement. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent

open Real Coordinate Linear

variable {κ R : Type} [Fintype κ] [Fintype R] {h b δ : ℝ}

def cap (R : Type) [Fintype R] (h : ℝ) : ℝ := 4 * √(Fintype.card R : ℝ) * h

theorem cap_nonneg (hh : 0 ≤ h) : 0 ≤ cap R h := by unfold cap; positivity

theorem cap_sq (R : Type) [Fintype R] (h : ℝ) :
    cap R h ^ 2 = 16 * Fintype.card R * h ^ 2 := by
  rw [cap, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  ring

theorem scale_mul_cap_sq (R : Type) [Fintype R] (b h : ℝ) :
    scale b ^ 2 * cap R h ^ 2 = (8 * bound) ^ 2 * Fintype.card R * (h / b) ^ 2 := by
  rw [scale, cap_sq]
  ring

theorem cap_le (hb : 0 < b) (hδ : h / b * √(Fintype.card R : ℝ) ≤ δ) :
    cap R h ≤ 4 * δ * b := by
  rw [cap]
  field_simp at hδ
  linarith

theorem card_initial_le (R : Type) [Fintype R] [Nonempty R] :
    Fintype.card (Option R) ≤ 3 * Fintype.card R := by
  have := Fintype.card_pos (α := R)
  rw [Fintype.card_option]
  omega

theorem card_increment_le (R : Type) [Fintype R] [Nonempty R] :
    Fintype.card (Option (R ⊕ R)) ≤ 3 * Fintype.card R := by
  have := Fintype.card_pos (α := R)
  rw [Fintype.card_option, Fintype.card_sum]
  omega

theorem size_le (hh : 0 ≤ h) (hκ : Fintype.card (Option κ) ≤ 3 * Fintype.card R) :
    √(Fintype.card (Option κ) : ℝ) * (2 * h) ≤ cap R h := by
  have hc : (Fintype.card (Option κ) : ℝ) ≤ 3 * Fintype.card R := by exact_mod_cast hκ
  have hs : √(Fintype.card (Option κ) : ℝ) ≤ 2 * √(Fintype.card R : ℝ) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card R)]
  exact (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 2 * h)).trans_eq (by unfold cap; ring)

theorem initial_size [Nonempty R] (hh : 0 ≤ h) :
    √(Fintype.card (Option R) : ℝ) * (2 * h) ≤ cap R h := size_le hh (card_initial_le R)

theorem increment_size [Nonempty R] (hh : 0 ≤ h) :
    √(Fintype.card (Option (R ⊕ R)) : ℝ) * (2 * h) ≤ cap R h := size_le hh (card_increment_le R)

theorem abs_displacement_le_cap {V : Type} [Fintype V] [DecidableEq V] {d : V → ℝ}
    {g : (V → ℝ) → V → ℝ} {s q : ℝ} {ρ : MeasureTheory.Measure ((V → ℝ) × (V → ℝ))}
    {c : ℝ → ℝ} {L : Matrix (Option κ) (Option κ) ℝ}
    (hL : Dissipative L q) (hq : 1 ≤ q) (hg : Gradient ρ c s (2 * h) g)
    (hb : 0 < b) (hd : ∀ i, 0 < d i) (hh : 0 ≤ h)
    (hκ : Fintype.card (Option κ) ≤ 3 * Fintype.card R)
    (z : Option κ × V → ℝ) (a : Option κ) (i : V) :
    |displacement L s (Coordinate.field b d g) z (a, i)| ≤ cap R h :=
  (hL.abs_displacement_le hq (hg.field_bounded hb hd) s z a i).trans (size_le hh hκ)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent
