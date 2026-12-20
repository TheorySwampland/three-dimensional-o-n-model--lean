module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Variation
import Mathlib.Tactic.Linarith

/-! Comparison between common sign envelopes under coordinatewise
oscillation bounds, os/vector/patch.md, lines 41–45. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open PhaseDiagram.Sign QuantumFieldTheory.SpinField.Critical.Replacement
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)

variable {D T : Finset Site} {p q s : Assignment D → ℝ}

private theorem adjusted_sign_mono (F : Assignment D → ℝ)
    (hF : ∀ i : ↥D, ∀ b c : Assignment D, (∀ j, j ≠ i → b j = c j) →
      |F b - F c| ≤ if i.val ∈ T then (2 : ℝ) else 0) :
    Monotone (fun b => signSum T b + F b) := by
  have step (i : ↥D) (b c : Assignment D) (he : ∀ j, j ≠ i → b j = c j) (hi : b i ≤ c i) :
      signSum T b + F b ≤ signSum T c + F c := by
    rcases hi.eq_or_lt with hi | hi
    · have : b = c := funext fun j => by
        by_cases hj : j = i
        · exact hj.symm ▸ hi
        · exact he j hj
      rw [this]
    have hbc : b ≤ c := fun j => by
      by_cases hj : j = i
      · exact hj.symm ▸ hi.le
      · exact (he j hj).le
    have hn (x : Site) (_ : x ∈ T) := sub_nonneg.mpr (signAt_mono x hbc)
    have hb : (if i.val ∈ T then (2 : ℝ) else 0) ≤ signSum T c - signSum T b := by
      rw [signSum, signSum, ← Finset.sum_sub_distrib]
      split
      · rename_i ht
        obtain ⟨h₁, h₂⟩ := Bool.lt_iff.mp hi
        refine le_trans ?_ (Finset.single_le_sum hn ht)
        simp only [signAt, dite_eq_left i.property, h₁, h₂]
        norm_num [sign]
      · exact Finset.sum_nonneg hn
    linarith only [((le_abs_self _).trans (hF i b c he)).trans hb]
  intro b c hbc
  let z (S : Finset ↥D) (i : ↥D) := if i ∈ S then c i else b i
  have h (S : Finset ↥D) : signSum T b + F b ≤ signSum T (z S) + F (z S) := by
    induction S using Finset.induction_on with
    | empty => simp [z]
    | @insert i S hi ih =>
      refine ih.trans (step i _ _ (fun j hj => ?_) ?_)
      · simp [z, hj]
      · simpa [z, hi] using hbc i
  simpa [z] using h Finset.univ

theorem abs_sign_le (hT : T ⊆ D) (hrp : Below (s ∘ reverse) p) (hps : Below p s)
    (hrq : Below (s ∘ reverse) q) (hqs : Below q s) (F : Assignment D → ℝ)
    (hF : ∀ i : ↥D, ∀ b c : Assignment D, (∀ j, j ≠ i → b j = c j) →
      |F b - F c| ≤ if i.val ∈ T then (2 : ℝ) else 0) :
    |(∑ b, F b * p b) - ∑ b, F b * q b| ≤ 2 * ∑ x ∈ T, ∑ b, signAt b x * s b := by
  have ha := adjusted_sign_mono F hF
  have hn := adjusted_sign_mono (T := T) (fun b => -F b) (fun i b c he => by
    rw [neg_sub_neg, abs_sub_comm]
    exact hF i b c he)
  have he : ∑ b, signSum T b * (s ∘ reverse) b = -∑ b, signSum T b * s b := by
    rw [← sum_reverse (fun b => signSum T b * (s ∘ reverse) b)]
    simp only [signSum_reverse hT, Function.comp_apply, reverse_twice _, neg_mul,
      Finset.sum_neg_distrib]
  have hs : ∑ b, signSum T b * s b = ∑ x ∈ T, ∑ b, signAt b x * s b := by
    simp only [signSum, Finset.sum_mul]
    exact Finset.sum_comm
  have bound {u v : Assignment D → ℝ} (hru : Below (s ∘ reverse) u) (hus : Below u s)
      (hrv : Below (s ∘ reverse) v) (hvs : Below v s) :
      (∑ b, F b * u b) - (∑ b, F b * v b) ≤ 2 * ∑ b, signSum T b * s b := by
    have h₁ := hus _ ha
    have h₂ := hrv _ ha
    have h₃ := hru _ hn
    have h₄ := hvs _ hn
    simp only [add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, he] at h₁ h₂ h₃ h₄
    linarith only [h₁, h₂, h₃, h₄]
  rw [← hs]
  exact abs_sub_le_iff.mpr ⟨bound hrp hps hrq hqs, bound hrq hqs hrp hps⟩

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
