module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Identity
import Mathlib.Data.Nat.Log

/-! The insertion of new slots into weighted tables, with operator bounds which do not
depend on the number of the slots. See positive/insert.md, the sections on symmetrization and on
large ranks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

open Finset Schatten

variable {V : Type} [Fintype V] [DecidableEq V] {b k : ℕ} [NeZero b] (Λ : Scale V)
  (P : Pick b k → Prop) [DecidablePred P] (r₀ : ℕ) (w : ℕ → ℕ)

/-- The new labels of small rank. -/
def lowPart : Matrix (Fin (b+k) → V) ((Fin b → V) × (Fin k → V)) ℝ :=
  simple Λ b k fun z S => P S ∧ Small Λ r₀ z S

/-- The new labels of the rank `r₀ * 2 ^ i` which are far from the others. -/
def farPart (i : ℕ) : Matrix (Fin (b+k) → V) ((Fin b → V) × (Fin k → V)) ℝ :=
  simple Λ b k fun z S => P S ∧ Middle Λ (r₀*2^i) z S ∧ Apart Λ (r₀*2^i) (w i) z S

/-- The new labels of the rank `r₀ * 2 ^ i` with a near neighbour. -/
def closePart (i : ℕ) (a : Fin b) (s : Fin 2) :
    Matrix (Fin (b+k) → V) ((Fin b → V) × (Fin k → V)) ℝ :=
  nearPart Λ k (w i) (fun z S => P S ∧ Middle Λ (r₀*2^i) z S ∧ ¬Apart Λ (r₀*2^i) (w i) z S) a s

variable {P r₀ w}

omit [Fintype V] [DecidableEq V] in
theorem rank_le_lead (z : Fin (b+k) → V) (S : Pick b k) {m : ℕ}
    (h : rank (Λ.height ∘ z) (S.equiv (.inl (S.lead (Λ.height ∘ z)))) < m) :
    ∀ i ∈ S.1, rank (Λ.height ∘ z) i < m := fun _ hi => (S.lead_spec _ hi).trans_lt h

/-- The insertion of the choices `P` applied to a table which is symmetric in the old slots. -/
theorem insert_identity (h₀ : 0 < r₀) (hL : Λ.L + b ≤ r₀) (hw : ∀ i, 0 < w i) {n : ℕ}
    (hn : b + k ≤ r₀ * 2^n) (g : (Fin b → V) × (Fin k → V) → ℝ)
    (hg : ∀ x y c, g (x, fun i => y (Equiv.swap (target c) c i)) = g (x, y))
    (z : Fin (b+k) → V) :
    ∑ S : Pick b k, (if P S then Λ.coef z S * g (S.split z) else 0) =
      ∑ q, lowPart Λ P r₀ z q * g q + ∑ i ∈ range n, (∑ q, farPart Λ P r₀ w i z q * g q +
        ∑ a, ∑ s, ∑ δ, ∑ q, closePart Λ P r₀ w i a s z q * block Λ (w i) a s δ g q) := by
  have h1 (i : ℕ) := sum_near Λ (hw i)
    (fun z S => P S ∧ Middle Λ (r₀*2^i) z S ∧ ¬Apart Λ (r₀*2^i) (w i) z S)
    (fun z S h => ((apart_or_near Λ (hL.trans (Nat.le_mul_of_pos_right r₀ (by positivity))) z S
      h.2.1).resolve_left h.2.2).1) g hg z
  simp only [lowPart, farPart, closePart, simple, gather_apply, h1]
  simp only [← sum_add_distrib]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  by_cases hS : P S
  · simp only [hS, true_and, ite_true, ite_mul, zero_mul]
    set ρ := rank (Λ.height ∘ z) (S.equiv (.inl (S.lead (Λ.height ∘ z)))) with hρ
    have h2 (i : ℕ) : ((if Middle Λ (r₀*2^i) z S ∧ Apart Λ (r₀*2^i) (w i) z S then
        Λ.coef z S * g (S.split z) else 0) +
          if Middle Λ (r₀*2^i) z S ∧ ¬Apart Λ (r₀*2^i) (w i) z S then
            Λ.coef z S * g (S.split z) else 0) =
        if Middle Λ (r₀*2^i) z S then Λ.coef z S * g (S.split z) else 0 := by
      by_cases h3 : Middle Λ (r₀*2^i) z S <;> by_cases h4 : Apart Λ (r₀*2^i) (w i) z S <;>
        simp [h3, h4]
    simp only [h2]
    have h3 (i : ℕ) : Middle Λ (r₀*2^i) z S ↔ r₀*2^i ≤ ρ ∧ ρ < r₀*2^(i+1) := by
      rw [Middle, ← hρ, pow_succ]
      constructor <;> rintro ⟨h4,h5⟩ <;> exact ⟨h4, by linarith⟩
    by_cases h4 : ρ < r₀
    · have h5 : Small Λ r₀ z S := h4
      rw [ite_eq_left h5, sum_eq_zero, add_zero]
      intro i _
      refine ite_eq_right fun h6 => ?_
      have h7 := ((h3 i).mp h6).1
      have := Nat.le_mul_of_pos_right r₀ (show 0 < 2^i by positivity)
      omega
    · have h5 : ¬Small Λ r₀ z S := h4
      push Not at h4
      rw [ite_eq_right h5, zero_add]
      have hq : ρ / r₀ ≠ 0 := (Nat.div_pos h4 h₀).ne'
      let i := Nat.log 2 (ρ / r₀)
      have h6 : Middle Λ (r₀*2^i) z S := by
        rw [h3]
        have h7 := Nat.pow_log_le_self 2 hq
        have h8 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (ρ / r₀)
        constructor
        · exact (Nat.mul_le_mul_left r₀ h7).trans (Nat.mul_div_le ρ r₀)
        · rw [Nat.div_lt_iff_lt_mul h₀] at h8
          rwa [mul_comm]
      have h7 : ρ < b + k := (rank_lt_card _).trans_le
        ((card_le_univ _).trans_eq (Fintype.card_fin _))
      have h8 : i ∈ range n := by
        rw [mem_range]
        by_contra! h9
        have h10 := ((h3 i).mp h6).1
        have h11 := Nat.mul_le_mul_left r₀ (Nat.pow_le_pow_right (n := 2) (by norm_num) h9)
        omega
      rw [sum_eq_single_of_mem i h8 fun j _ hj => ?_, ite_eq_left h6]
      refine ite_eq_right fun h9 => hj ?_
      obtain ⟨h10,h11⟩ := (h3 j).mp h9
      obtain ⟨h12,h13⟩ := (h3 i).mp h6
      have h14 : 2^j < 2^(i+1) := Nat.lt_of_mul_lt_mul_left (h10.trans_lt h13)
      have h15 : 2^i < 2^(j+1) := Nat.lt_of_mul_lt_mul_left (h12.trans_lt h11)
      have h16 := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).mp h14
      have h17 := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).mp h15
      omega
  · simp only [hS, false_and, ite_false, zero_mul, add_zero, sum_const_zero]

theorem top_lowPart_le : top (lowPart (k := k) Λ P r₀) ≤ (Λ.v^b)⁻¹ * √((r₀:ℝ)^b) := by
  have h := top_simple_le (b := b) (k := k) Λ (P := fun z S => P S ∧ Small Λ r₀ z S) (m := r₀)
    (D := 1) zero_le_one fun z S h => ⟨rank_le_lead Λ z S h.2, by
      rw [mul_one]; exact Λ.coef_le z S⟩
  rwa [mul_one] at h

theorem top_farPart_le (hb : 2*b ≤ r₀) (i : ℕ) : top (farPart (k := k) Λ P r₀ w i) ≤
    (Λ.v^b)⁻¹ * √(((2*(r₀*2^i) : ℕ) : ℝ)^b) *
      Real.exp (-(w i * (((r₀*2^i : ℕ) : ℝ)/2)^Λ.A / (2*Λ.T))) := by
  refine top_simple_le (b := b) (k := k) Λ (Real.exp_pos _).le fun z S h =>
    ⟨rank_le_lead Λ z S h.2.1.2, ?_⟩
  refine Λ.coef_le_exp z S (le_trans ?_ h.2.2)
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine Real.rpow_le_rpow (by positivity) ?_ Λ.A_nonneg
  have h1 : r₀*2^i < b + k := h.2.1.1.trans_lt ((rank_lt_card _).trans_le
    ((card_le_univ _).trans_eq (Fintype.card_fin _)))
  have h2 := Nat.le_mul_of_pos_right r₀ (show 0 < 2^i by positivity)
  have h3 : r₀*2^i ≤ 2 * min (r₀*2^i) k := by omega
  rw [div_le_iff₀ two_pos]
  have h4 : ((r₀*2^i : ℕ) : ℝ) ≤ ((2 * min (r₀*2^i) k : ℕ) : ℝ) := Nat.cast_le.mpr h3
  push_cast at h4 ⊢
  linarith

theorem top_closePart_le (hL : Λ.L + b ≤ r₀) (i : ℕ) (a : Fin b) (s : Fin 2) :
    top (closePart (k := k) Λ P r₀ w i a s) ≤
      (Λ.v^b)⁻¹ * √(((2*(r₀*2^i) : ℕ) : ℝ)^b * (4*(r₀*2^i) : ℕ)) := by
  refine top_nearPart_le Λ (Nat.cast_nonneg _) (fun z S h => ⟨rank_le_lead Λ z S h.2.1.2, ?_⟩) a s
  obtain ⟨h1,h2⟩ := (apart_or_near Λ (hL.trans (Nat.le_mul_of_pos_right r₀ (by positivity))) z S
    h.2.1).resolve_left h.2.2
  exact ⟨h1, by exact_mod_cast h2⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
end
