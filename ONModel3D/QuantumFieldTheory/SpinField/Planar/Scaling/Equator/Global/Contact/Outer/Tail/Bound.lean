module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Tail.Average
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # A uniform exponent for the binary tail -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Tail

open Matrix Real UniqueCFT.Entropy
open scoped MatrixOrder

variable {M : Type*} [Fintype M] [DecidableEq M] {ρ σ : Matrix M M ℝ} {K p : ℝ}

theorem effect (hp : 0 ≤ p) (hK : 0 ≤ K) (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (ht : ρ.trace = 1)
    (h : ∀ L : ℝ, 1 ≤ L → ∀ E : Matrix M M ℝ, E.PosSemidef → E ≤ 1 →
      (ρ * E).trace ≤ 2 * exp (3 * L) * (σ * E).trace + K / L^p)
    (u : ℝ) (hu : 1 ≤ u) {E : Matrix M M ℝ} (hE : E.PosSemidef) (he : E ≤ 1) :
    (ρ * E).trace ≤ exp u * (σ * E).trace + ((1 + K) * (4 : ℝ)^p) / u^p := by
  have hup : 0 < u := zero_lt_one.trans_le hu
  have hn := Cut.positive hσ hE
  by_cases hu₄ : 4 ≤ u
  · let L := u / 4
    have hL : 1 ≤ L := by dsimp [L]; linarith only [hu₄]
    have heL : 2 ≤ exp L :=
      (show (2 : ℝ) ≤ L + 1 by linarith only [hL]).trans (add_one_le_exp L)
    have hm : 2 * exp (3 * L) ≤ exp u := by
      refine (mul_le_mul_of_nonneg_right heL (exp_pos _).le).trans_eq ?_
      rw [← exp_add]
      congr 1
      unfold L
      ring
    have htail : K / L^p ≤ ((1 + K) * (4 : ℝ)^p) / u^p := by
      dsimp only [L]
      rw [div_rpow hup.le (by norm_num : (0 : ℝ) ≤ 4), div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) (rpow_nonneg (by norm_num) _)) <| (rpow_pos_of_pos hup _).le
    exact (h L hL E hE he).trans (add_le_add (mul_le_mul_of_nonneg_right hm hn) htail)
  have h' := trace_mono_right hρ he
  rw [Matrix.mul_one, ht] at h'
  have hu' : u^p ≤ (4 : ℝ)^p := rpow_le_rpow hup.le (le_of_not_ge hu₄) hp
  have hk' : (4 : ℝ)^p ≤ (1 + K) * (4 : ℝ)^p := by
    conv_lhs => rw [← one_mul ((4 : ℝ)^p)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK) (rpow_nonneg (by norm_num) _)
  have hh : 1 ≤ ((1 + K) * (4 : ℝ)^p) / u^p := by
    rw [le_div_iff₀ (rpow_pos_of_pos hup _), one_mul]
    exact hu'.trans hk'
  exact h'.trans (hh.trans (le_add_of_nonneg_left (mul_nonneg (exp_pos _).le hn)))

variable {I J U V : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype U] [Fintype V]
    {R : Matrix (I × J) (I × J) ℝ} {D : U → V → Matrix (I × J) (I × J) ℝ}
    {A : U → Matrix I I ℝ} {B : V → Matrix J J ℝ} {w : U → V → ℝ}
    {a : U → ℝ} {b : V → ℝ} {KA KB KD : ℝ}

theorem soft (hp : 0 ≤ p) (hKA : 0 ≤ KA) (hKB : 0 ≤ KB) (hKD : 0 ≤ KD)
    (hR : R.PosSemidef) (hRt : R.trace = 1)
    (hw : ∀ i j, 0 ≤ w i j) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hD : ∀ i j, (D i j).PosSemidef) (ht : ∀ i j, (D i j).trace = 1)
    (hA : ∀ i, (A i).PosSemidef) (hB : ∀ j, (B j).PosSemidef)
    (hρ : R = ∑ i, ∑ j, w i j • D i j)
    (hl : ∀ i, (∑ j, w i j • traceRight (D i j)) = a i • A i)
    (hr : ∀ j, (∑ i, w i j • traceLeft (D i j)) = b j • B j)
    (hleft : ∀ L : ℝ, 1 ≤ L → (∑ i, a i * Spectrum.loss (A i) (hA i) L) ≤ KA / L^p)
    (hright : ∀ L : ℝ, 1 ≤ L → (∑ j, b j * Spectrum.loss (B j) (hB j) L) ≤ KB / L^p)
    (hbad : ∀ L : ℝ, 1 ≤ L → badMass w a b L ≤ KD / L^p) :
    Soft R (Mutual.product R) ((1 + (2 * (KA + KB) + KD)) * (4 : ℝ)^p) p := by
  have hK : 0 ≤ 2 * (KA + KB) + KD := by positivity
  have h (L : ℝ) (hL : 1 ≤ L) (E : Matrix (I × J) (I × J) ℝ) (hE : E.PosSemidef)
      (he : E ≤ 1) :
      (R * E).trace ≤ 2 * exp (3 * L) * (Mutual.product R * E).trace +
        (2 * (KA + KB) + KD) / L^p := by
    have hs := at_level hw ha hb hD ht hA hB hρ hl hr L hE he
    have h₁ := hleft L hL
    have h₂ := hright L hL
    have h₃ := hbad L hL
    rw [add_div, mul_div_assoc, add_div]
    linarith only [hs, h₁, h₂, h₃]
  intro u hu E hE he
  exact effect hp hK hR (Mutual.product_posSemidef hR) hRt h u hu
    (projection_nonneg hE he) (Matrix.le_iff.mpr (complement_nonneg hE he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Tail
end
