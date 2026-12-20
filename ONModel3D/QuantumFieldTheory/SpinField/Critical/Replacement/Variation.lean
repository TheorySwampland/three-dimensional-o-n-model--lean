module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Envelope

/-! The finite sign comparison in continuity/resample.md (5).
For a local test of oscillation at most 2 B, adding B times the sum of
the observed signs makes both signs of the test increasing. Comparing
these two tests between the common envelopes gives the variation bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Sign
open scoped Topology InnerProductSpace NNReal

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {Λ Ω S : Finset Site} {u : Spin N} {σ τ : SpinConfiguration N}
  {T : Finset Site} {B : ℝ}

open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)

def signSum (T : Finset Site) (b : Assignment Λ) := ∑ x ∈ T, signAt b x

theorem signAt_mono (x : Site) : Monotone (fun b : Assignment Λ => signAt b x) := by
  intro b c h
  by_cases hx : x ∈ Λ
  · simp only [signAt,dite_eq_left hx]
    rcases (h ⟨x,hx⟩).eq_or_lt with he | hl
    · rw [he]
    · obtain ⟨hb,hc⟩ := Bool.lt_iff.mp hl
      rw [hb,hc]
      norm_num [sign]
  · simp only [signAt,dite_eq_right hx,le_refl]

theorem signSum_reverse (hT : T ⊆ Λ) (b : Assignment Λ) :
    signSum T (reverse b) = -signSum T b := by
  rw [signSum,signSum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [signAt,dite_eq_left (hT hx),reverse]
  cases b ⟨x,hT hx⟩ <;> norm_num [sign]

theorem adjusted_mono (F : Assignment Λ → ℝ)
    (hd : DependsOn F (Subtype.val ⁻¹' (T : Set Site))) (hb : ∀ b, |F b| ≤ B) :
    Monotone fun b => B * signSum T b + F b := by
  intro b c h
  change B * signSum T b + F b ≤ B * signSum T c + F c
  have hn : 0 ≤ B := (abs_nonneg _).trans (hb b)
  have hle (x : Site) (_ : x ∈ T) := sub_nonneg.mpr (signAt_mono x h)
  by_cases he : ∀ i : ↥Λ, i.val ∈ T → b i = c i
  · rw [hd he]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x _ => signAt_mono x h) hn) le_rfl
  · obtain ⟨i,hi,hi'⟩ := not_forall₂.mp he
    obtain ⟨h₁,h₂⟩ := Bool.lt_iff.mp (lt_of_le_of_ne (h i) hi')
    have hx : signAt c i.val - signAt b i.val = 2 := by
      simp only [signAt,dite_eq_left i.property,h₁,h₂]
      norm_num [sign]
    have hj : 2 ≤ signSum T c - signSum T b := by
      rw [signSum,signSum,← Finset.sum_sub_distrib]
      exact hx.symm.le.trans (Finset.single_le_sum hle hi)
    linarith only [mul_le_mul_of_nonneg_left hj hn,(abs_le.mp (hb b)).2,(abs_le.mp (hb c)).1]

theorem Below.local_le {p q r s : Assignment Λ → ℝ}
    (hp : Below r p) (hp' : Below p s) (hq : Below r q) (hq' : Below q s)
    (F : Assignment Λ → ℝ) (hd : DependsOn F (Subtype.val ⁻¹' (T : Set Site)))
    (hb : ∀ b, |F b| ≤ B) :
    (∑ b, F b * p b) - (∑ b, F b * q b) ≤
      B * ((∑ b, signSum T b * s b) - (∑ b, signSum T b * r b)) := by
  have ha := adjusted_mono F hd hb
  have hn := adjusted_mono (fun b => -F b) (T := T)
    (fun _ _ he => congrArg Neg.neg (hd he)) (B := B) (by simpa using hb)
  have h₁ := hp' _ ha
  have h₂ := hq _ ha
  have h₃ := hp _ hn
  have h₄ := hq' _ hn
  simp only [add_mul,neg_mul,mul_assoc,Finset.sum_add_distrib,Finset.sum_neg_distrib,
    ← Finset.mul_sum] at h₁ h₂ h₃ h₄
  linarith only [h₁,h₂,h₃,h₄]

theorem abs_sign_sub_free (hβ : 0 ≤ β) (u : Spin N) (σ : SpinConfiguration N) (hT : T ⊆ Λ)
    (F : Assignment Λ → ℝ) (hd : DependsOn F (Subtype.val ⁻¹' (T : Set Site)))
    (hb : ∀ b, |F b| ≤ B) :
    |(∑ b, F b * chance u β σ b) - ∑ b, F b * freeChance u β σ b| ≤
      2 * B * ∑ x ∈ T, plusMag u β Λ σ x := by
  let p := fun b : Assignment Λ => chance u β (positive u σ) b
  have he : ∑ b, signSum T b * (p ∘ reverse) b = -∑ b, signSum T b * p b := by
    rw [← sum_reverse (fun b => signSum T b * (p ∘ reverse) b)]
    simp only [signSum_reverse hT,Function.comp_apply,reverse_twice _,neg_mul,Finset.sum_neg_distrib]
  have hg : ∑ b, signSum T b * p b = ∑ x ∈ T, plusMag u β Λ σ x := by
    simp only [signSum,Finset.sum_mul,p,plusMag]
    exact Finset.sum_comm
  have h₁ := Below.local_le (below_chance u hβ σ) (chance_below u hβ σ)
    (below_freeChance u hβ σ) (freeChance_below u hβ σ) F hd hb
  have h₂ := Below.local_le (below_freeChance u hβ σ) (freeChance_below u hβ σ)
    (below_chance u hβ σ) (chance_below u hβ σ) F hd hb
  have hs : B * ((∑ b, signSum T b * p b) - (∑ b, signSum T b * (p ∘ reverse) b)) =
      2 * B * ∑ x ∈ T, plusMag u β Λ σ x := by rw [he,hg]; ring
  rw [← hs]
  exact abs_sub_le_iff.mpr ⟨h₁,h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
end
