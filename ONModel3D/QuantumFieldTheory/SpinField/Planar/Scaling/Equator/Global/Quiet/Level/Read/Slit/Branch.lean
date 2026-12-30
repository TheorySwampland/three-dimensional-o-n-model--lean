module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Slit.Prepare
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A charge estimate with a logarithmic cost to the power three
halves. Each matrix test is kept fixed while passing to the supremum
of the errors at larger preparation scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read

open Mix Real Set
open UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M P Q X F : VonNeumannAlgebra H} {Ω x : H} {A B s : ℝ} {Y : H →L[ℂ] H}

structure SlitBound (M : VonNeumannAlgebra H) (Ω : H) (P Q X : VonNeumannAlgebra H)
    (B : ℝ) : Prop where
  one : 1 ≤ B
  small : Approximable P
  large : Approximable Q
  nested : P ≤ Q
  apart : Apart Q X
  bound : ∀ Y ∈ M.commutant, ∀ s : ℝ, 1 ≤ s → ‖Y‖ ≤ exp (4*(2*s)^16) →
    ∀ F, Factor F → F ≤ X → s^6 * gain F P Q (Y Ω) ≤ B * (s^30 * ‖Y Ω‖^2 + 1)

namespace SlitBound

theorem separate (h : SlitBound M Ω P Q X B) (hF : F ≤ X) : Apart F Q :=
  h.apart.symm.mono hF le_rfl

private theorem square {v : ℝ} (hs : 1 ≤ s) (hv : 0 ≤ v) (hb : s^15*v ≤ 2*A) :
    s^30*v^2 ≤ 4*A^2 ∧ s^6*v^2 ≤ 4*A^2 := by
  have h₁ := pow_le_pow_left₀ (mul_nonneg (pow_nonneg (zero_le_one.trans hs) _) hv) hb 2
  have h₂ : s^30*v^2 ≤ 4*A^2 := by linarith only [h₁]
  exact ⟨h₂,(mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs (by decide : 6 ≤ 30))
    (sq_nonneg _)).trans h₂⟩

variable [Nontrivial H]

private theorem split (h : SlitBound M Ω P Q X B) (ha : 1 ≤ A) (hs : 1 ≤ s)
    (hf : Factor F) (hF : F ≤ X) (hy : Y ∈ M.commutant)
    (hn : ‖Y‖ ≤ exp (4*(2*s)^16)) (hv : s^15*‖Y Ω‖ ≤ 2*A) (hx : s^15*‖x‖ ≤ 2*A) :
    s^6 * gain F P Q (x+Y Ω) ≤ 2*(s^6 * gain F P Q x) + 300*(B*A^3) := by
  have h₁ := gain_add_le hf h.small h.large h.nested (h.separate hF) x (Y Ω)
  have h₂ := h.bound _ hy _ hs hn _ hf hF
  have h₃ : A^2 ≤ B*A^3 := (pow_le_pow_right₀ ha (by decide : 2 ≤ 3)).trans
    (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans ha) _) h.one)
  have h₄ : s^30 * ‖Y Ω‖^2 + 1 ≤ 5*A^3 := by
    linarith only [(square hs (norm_nonneg _) hv).1,pow_le_pow_right₀ ha (by decide : 2 ≤ 3),
      one_le_pow₀ ha (n := 3)]
  linarith only [mul_le_mul_of_nonneg_left h₁ (pow_nonneg (zero_le_one.trans hs) 6),h₂,h₃,
    mul_le_mul_of_nonneg_left h₄ (zero_le_one.trans h.one),sq_nonneg A,
    (square hs (norm_nonneg _) hv).2,(square hs (norm_nonneg _) hx).2]

private theorem remainder (h : SlitBound M Ω P Q X B) (hx : SlitReady M Ω x A 3)
    (hf : Factor F) (hF : F ≤ X) (hs : 1 ≤ s) (hy : SlitFit M Ω x A 3 s Y) :
    s^6 * gain F P Q (x-Y Ω) ≤ 600*(B*A^3) := by
  let D : Set ℝ :=
    {d | ∃ t : ℝ, 1 ≤ t ∧ ∃ Z, SlitFit M Ω x A 3 t Z ∧ d = t^6 * gain F P Q (x-Z Ω)}
  have hm : s^6 * gain F P Q (x-Y Ω) ∈ D := ⟨s,hs,Y,hy,rfl⟩
  have h₁ : A ≤ 2*A := by linarith only [hx.one]
  obtain ⟨C,hC,hc⟩ := gain_bounded hf (h.separate hF) P
  have hb : BddAbove D := by
    refine ⟨C * (4*A^2),?_⟩
    rintro _ ⟨t,ht,Z,hz,rfl⟩
    refine (mul_le_mul_of_nonneg_left (hc _) (pow_nonneg (zero_le_one.trans ht) 6)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (square ht (norm_nonneg _) (hz.error.trans h₁)).2 hC
  have hi : sSup D ≤ sSup D / 2 + 300*(B*A^3) := by
    refine csSup_le ⟨_,hm⟩ ?_
    rintro _ ⟨t,ht,Z,hz,rfl⟩
    have ht' : 1 ≤ 2*t := by linarith only [ht]
    obtain ⟨W,hw⟩ := hx.at_scale _ ht'
    have ht₁ : (2*t)^6 * gain F P Q (x-W Ω) ≤ sSup D :=
      le_csSup hb ⟨_,ht',W,hw,rfl⟩
    have ht₂ := h.split hx.one ht hf hF (sub_mem hw.remote hz.remote)
      (hz.next_norm ht hw) (hz.difference ht hw) ((hw.next_error ht).trans h₁)
    have ht₃ := mul_nonneg (pow_nonneg (zero_le_one.trans ht) 6)
      (gain_nonneg hf h.nested (h.separate hF) (x-W Ω))
    have he : (x-W Ω)+(W-Z) Ω = x-Z Ω := by rw [sub_apply]; abel
    rw [he] at ht₂
    linarith only [ht₁,ht₂,ht₃]
  exact (le_csSup hb hm).trans (by linarith only [hi])

theorem gain_scale (h : SlitBound M Ω P Q X B) (hx : SlitReady M Ω x A 3)
    (hf : Factor F) (hF : F ≤ X) (hs : 1 ≤ s) (hv : s^15 * ‖x‖ ≤ A) :
    s^6 * gain F P Q x ≤ 1500*(B*A^3) := by
  obtain ⟨Y,hy⟩ := hx.at_scale s hs
  have hn : ‖Y‖ ≤ exp (4*(2*s)^16) :=
    hy.norm.trans (exp_le_exp.mpr (by linarith only [one_le_pow₀ hs (n := 16)]))
  have ha : s^15 * ‖Y Ω‖ ≤ 2*A := by
    have h₁ := norm_sub_le x (x-Y Ω)
    rw [sub_sub_cancel] at h₁
    refine (mul_le_mul_of_nonneg_left h₁ (pow_nonneg (zero_le_one.trans hs) 15)).trans ?_
    rw [mul_add,two_mul]
    exact add_le_add hv hy.error
  have ht := h.split hx.one hs hf hF hy.remote hn ha
    (hy.error.trans (show A ≤ 2*A by linarith only [hx.one]))
  rw [sub_add_cancel] at ht
  linarith only [ht,h.remainder hx hf hF hs hy]

theorem charge (h : SlitBound M Ω P Q X B) (hx : SlitPrepared M Ω x A) (hn : ‖x‖ = 1) :
    chargeAt x P Q X ≤ ENNReal.ofReal (1500*(B*A^3)) := by
  refine chargeAt_le fun F hf hF => ENNReal.ofReal_le_ofReal ?_
  have ht := h.gain_scale hx.relax hf hF (s := 1) le_rfl (by rw [one_pow,one_mul,hn]; exact hx.one)
  rwa [one_pow,one_mul,gain_unit hn] at ht

end SlitBound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read
end
