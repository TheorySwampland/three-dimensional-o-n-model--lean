module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Coin.Force
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith

/-! One frequency and repetition count control the mean error, the
single-coin displacement and the derivative of the sine response. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Coin

open UniqueCFT.Report (Law)
open Recovery.Letter
open Recovery.Letter.Harmonic (trial estimate)
open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {R d s : ℝ}

private theorem bias (hs : 0 < s) (hu : s ≤ 1) (hd : s * R^3 ≤ d) {x : ℝ} (hx : |x| ≤ R) :
    |Real.sin (s*x)/s - x| ≤ d := by
  rw [abs_sub_comm,show x - Real.sin (s*x)/s = (s*x-Real.sin (s*x))/s by
    rw [sub_div,mul_div_cancel_left₀ _ hs.ne'],abs_div,abs_of_pos hs,div_le_iff₀ hs]
  refine (Real.abs_sub_sin_le _).trans ?_
  rw [abs_mul,abs_of_pos hs,mul_pow]
  have hR := (abs_nonneg _).trans hx
  linarith only [mul_le_mul_of_nonneg_right hd hs.le,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx 3) (pow_nonneg hs.le 3),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ s^2 * R^3 by positivity),
    show 0 ≤ s^2 * R^3 by positivity]

private theorem error_norm {n : ℕ} (x : I → ℝ)
    (h : ∀ i, (trial n s x).mean (fun y => |estimate s y i - x i|) ≤ d) :
    (trial n s x).mean (fun y => ‖estimate s y - x‖) ≤ Fintype.card I * d := by
  refine ((trial n s x).mean_mono (g := fun y => ∑ i, |estimate s y i - x i|) ?_).trans ?_
  · intro y
    refine (pi_norm_le_iff_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)).mpr fun i => ?_
    rw [Pi.sub_apply,Real.norm_eq_abs]
    exact single_le_sum (f := fun j => |estimate s y j - x j|)
      (fun _ _ => abs_nonneg _) (mem_univ i)
  rw [Law.mean_sum]
  exact (sum_le_card_nsmul _ _ d (fun i _ => h i)).trans_eq (by rw [card_univ,nsmul_eq_mul])

theorem accuracy (hR : 0 < R) (hd : 0 < d) :
    ∃ (n : ℕ) (s : ℝ), 0 < n ∧ 0 < s ∧ gap n s ≤ d ∧
      ∀ {J : Type} [Fintype J] [DecidableEq J] (x : J → ℝ), ‖x‖ ≤ R →
        (trial n s x).mean (fun y => ‖estimate s y - x‖) ≤ Fintype.card J * d ∧
        ∀ i, |Real.cos (s*x i) - 1| ≤ d := by
  let s := min 1 (min (d/2/R^3) (d/R))
  have hs : 0 < s := by unfold s; positivity
  have hb : s * R^3 ≤ d/2 :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hc : s * R ≤ d :=
    (le_div_iff₀ hR).mp ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨n,hn⟩ := exists_nat_gt (max (64/(d/2*s)^2) (8/(d*s)))
  have h₁ := (le_max_left _ _).trans_lt hn
  have h₂ := (le_max_right _ _).trans_lt hn
  have hp := (by positivity : 0 < 8/(d*s)).trans h₂
  have hn' := (Nat.cast_pos (α := ℝ)).mp hp
  refine ⟨n,s,hn',hs,?_,?_⟩
  · rw [gap,div_le_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ (by positivity)).mp h₂]
  intro J _ _ x hx
  have hr (i) : |x i| ≤ R := (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm x i).trans hx)
  refine ⟨error_norm x fun i => ?_,fun i => ?_⟩
  · refine ((trial n s x).mean_mono
      (fun y => abs_sub_le (estimate s y i) (Real.sin (s*x i)/s) (x i))).trans ?_
    rw [Law.mean_add,Law.mean_const]
    exact (add_le_add (Harmonic.dispersion hn' hs (half_pos hd) h₁.le x i)
      (bias hs (min_le_left _ _) hb (hr i))).trans_eq (add_halves _)
  have h := Real.abs_cos_sub_cos_le (s*x i) 0
  rw [Real.cos_zero,sub_zero,abs_mul,abs_of_pos hs] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (hr i) hs.le).trans hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Coin
