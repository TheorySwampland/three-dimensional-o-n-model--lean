module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Pure.Exponent

/-! The degree-two and higher part of the exponential is charged by an ordinary
geometric sum of operator bounds. Truncating at the total degree of both observed tables
introduces no error. See work/deficit.md, discrete remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair

open Finset Table.Partition Table.Partition.Series Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)

open scoped Classical

variable {V : Type} {P : Form V → ℝ → Prop} {D F : Form V} {J : ℕ} {u x : ℝ}

/-- Terms of degree at least two, with n summands. -/
def tail (n : ℕ) (F : Form V) : Form V :=
  ∑ k ∈ range n, scalar (((k+2).factorial:ℝ)⁻¹) * F^(k+2)

theorem polynomial_form (n : ℕ) (F : Form V) (a b : Entry V) :
    (1 + F + tail n F : Form V) a b = polynomial (n+1) (F a b) := by
  rw [polynomial,sum_range_succ',sum_range_succ']
  simp only [tail,Pi.add_apply,Pi.one_apply,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply,
    scalar,zero_add,pow_zero,pow_one,Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,inv_one,
    map_one,one_mul]
  rw [add_comm,add_assoc,add_comm 1 (F a b)]

theorem tail_exact {a b : Entry V} (h₀ : F a b ∅ = 0) (ha : a.1 ≤ J) (hb : b.1 ≤ J)
    (S : Finset (Walk.Joint a b)) :
    (1 + F + tail (2*J) F : Form V) a b S = expo (F a b) S := by
  rw [polynomial_form]
  refine polynomial_eq h₀ ((card_le_univ S).trans ?_)
  change Fintype.card (Fin a.1 ⊕ Fin b.1) ≤ 2*J+1
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  omega

private theorem geometric (hx : 0 ≤ x) (hs : x ≤ 1/2) (n : ℕ) :
    ∑ k ∈ range n, x^k ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ',← mul_sum,pow_zero]
    nlinarith

theorem Price.tail_bound (h : Price P D J u) (hF : Acts P F x) (hs : x ≤ 1/2)
    (n : ℕ) : Acts P (tail n F) (2*x^2) := by
  have hx := hF.nonneg
  have h₁ (k : ℕ) : Acts P (scalar (((k+2).factorial:ℝ)⁻¹) * F^(k+2)) (x^k * x^2) := by
    refine h.grow (h.scaled _ (Price.power hF (k+2))) ?_
    rw [← pow_add]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.factorial_pos (k+2)))
  refine h.grow (h.sum (range n) fun k _ => h₁ k) ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (geometric hx hs n) (sq_nonneg _)

/-- The tail after restoring the subtracted linear response. -/
theorem Price.tails (h : Price P D J u) (hD : Natural D) (h₀ : ∀ a b, D a b ∅ = 0)
    {θ : ℝ} (hθ : |θ| ≤ 2) (hu : 0 ≤ u) (hs : u ≤ 1/10000) :
    let A := exponent θ D
    Acts P (remainder θ D + tail (2*J) A) (2100*u^2) ∧
      Acts P (scalar θ * (A + tail (2*J) A)) (100*u) := by
  intro A
  have h₁ := h.acts_remainder hD h₀ hu hθ (by linarith)
  have h₂ := h.acts_exponent hD h₀ hu hθ (by linarith)
  have h₃ := h.tail_bound h₂ (by linarith) (2*J)
  refine ⟨h.grow (h.plus h₁ h₃) ?_,h.grow (h.scaled θ (h.plus h₂ h₃)) ?_⟩
  · nlinarith [sq_nonneg u]
  · refine (mul_le_mul_of_nonneg_right hθ (add_nonneg h₂.nonneg h₃.nonneg)).trans ?_
    nlinarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair
end
