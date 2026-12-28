module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Delete
import Mathlib.Tactic.Positivity

/-! Separation at fixed coefficient order by deleting barriers in
two copies simultaneously. The loss counts subsets of the barriers,
independent of how many local factors were assigned to each one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield

open Finset PowerSeries
open scoped Classical

variable {Ω B U V I : Type} {s : Finset Ω} {q : Ω → ℝ}
    {b : Ω → B} {u : Ω → U} {v : Ω → V} {k : ℕ}
    {S : Finset I} {F : I → Ω → Direction} {G : Ω → Direction} {K T δ : ℝ}

theorem delete_bound (hk : k < S.card)
    (hf : ∀ i ∈ S, ∀ x ∈ s, constantCoeff (F i x) = 1) (q : Ω → ℝ)
    (b : Ω → B) (u : Ω → U) (v : Ω → V) (x : Ω) (G : Ω → Direction) :
    |coeff k (defect b u v s q (weight S F G ∅) x)| ≤
      ∑ J ∈ S.powerset.erase ∅, |coeff k (defect b u v s q (weight S F G J) x)| := by
  have h := cancel_defect hk hf q b u v x G
  rw [← add_sum_erase _ _ (empty_mem_powerset S), card_empty, pow_zero, one_mul] at h
  rw [eq_neg_of_add_eq_zero_left h, abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun J _ => ?_)
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, le_refl]

/-- The real swap and the admissible cut may be different for each
nonempty deletion. In particular k+1 candidate gaps suffice. -/
theorem separation (hq : ∀ x ∈ s, 0 ≤ q x) (hk : k < S.card)
    (hf : ∀ i ∈ S, ∀ x ∈ s, constantCoeff (F i x) = 1)
    (ht : 0 < T) (hK : 0 ≤ K) (hd : 0 ≤ δ)
    (hc : ∀ J ⊆ S, J.Nonempty → ∃ σ : Ω → Ω → Ω,
      Cut s b u v σ (weight S F G J) ∧ mix s q b σ δ)
    (hm : ∀ J ⊆ S, J.Nonempty →
      ∑ x ∈ s, q x * testNorm k 1 (weight S F G J x)^4 ≤ K) :
    ∑ x ∈ s, q x * |coeff k (defect b u v s q (weight S F G ∅) x)| ≤
      (2:ℝ)^S.card * (T * δ + 8 * K / T) := by
  refine (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
    (delete_bound hk hf q b u v x G) (hq x hx)).trans ?_
  simp only [mul_sum]
  rw [sum_comm]
  have hu (J : Finset I) (hJ : J ∈ S.powerset.erase ∅) :
      ∑ x ∈ s, q x * |coeff k (defect b u v s q (weight S F G J) x)| ≤
        T * δ + 8 * K / T := by
    obtain ⟨hne, hs⟩ := mem_erase.mp hJ
    have h₁ := ne_empty_iff_nonempty.mp hne
    have h₂ := mem_powerset.mp hs
    obtain ⟨σ, hσ, hmix⟩ := hc J h₂ h₁
    exact estimate hq ht hσ hmix (hm J h₂ h₁)
  refine (sum_le_sum hu).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  simpa only [card_powerset, Nat.cast_pow, Nat.cast_ofNat] using
    Nat.cast_le (α := ℝ) |>.mpr (show (S.powerset.erase ∅).card ≤ S.powerset.card from card_erase_le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield
