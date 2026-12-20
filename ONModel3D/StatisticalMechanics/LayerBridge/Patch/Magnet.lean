module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Sign
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Oscillation
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Bond
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positive-boundary magnetization and its one-coordinate oscillation,
os/vector/patch.md, lines 43–49. The fixed exterior is independent
of the supplied profile. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open PhaseDiagram.Sign
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Amplitude (prob prob_pos sum_prob w w_pos mass mass_pos continuous_w continuous_mass)
open Replacement (signAt abs_signAt signAt_mono signSum signSum_reverse reverse reverse_twice sum_reverse)

variable {D : Finset Site} {β : ℝ} {z y : Site → ℝ}

theorem plus_out (β : ℝ) (z : Site → ℝ) {x : Site} (hx : x ∉ D) :
    plus β D z x = 1 := by
  simp only [plus, signAt, dite_eq_right hx, one_mul, sum_prob]

theorem plus_nonneg (hβ : 0 ≤ β) (hi : ∀ x ∈ D, 0 ≤ z x) (x : Site) :
    0 ≤ plus β D z x := by
  by_cases hx : x ∈ D
  · have hr (b : Assignment D) : signAt (reverse b) x = -signAt b x := by
      simpa only [signSum, Finset.sum_singleton] using
        signSum_reverse (Finset.singleton_subset_iff.mpr hx) b
    have ho := prob_order (D := D) (z := withExterior D z (-1)) (y := withExterior D z 1) hβ
      (fun i h => by simp [withExterior, h, hi i h])
      (fun i h => by simp [withExterior, h])
    have he := ho _ (signAt_mono x)
    rw [← sum_reverse (fun b : Assignment D => signAt b x * prob β (withExterior D z (-1)) b)]
      at he
    simp only [hr, prob_neg, reverse_twice _, neg_mul, Finset.sum_neg_distrib] at he
    exact neg_le_self_iff.mp he
  · rw [plus_out β z hx]
    exact zero_le_one

theorem abs_plus (β : ℝ) (D : Finset Site) (z : Site → ℝ) (x : Site) :
    |plus β D z x| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul, abs_signAt, abs_of_pos (prob_pos _ _ _), one_mul, sum_prob, le_refl]

theorem continuous_withExterior (D : Finset Site) (c : ℝ) :
    Continuous (fun z => withExterior D z c) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ D
  · simp only [withExterior, ite_eq_left hi]
    exact continuous_apply i
  · simp only [withExterior, ite_eq_right hi]
    exact continuous_const

theorem continuous_plus (β : ℝ) (D : Finset Site) (x : Site) :
    Continuous (fun z => plus β D z x) := by
  have hp (b : Assignment D) : Continuous (fun z => prob β z b) :=
    (continuous_w β b).div (continuous_mass β D) (fun z => (mass_pos β D z).ne')
  exact continuous_finsetSum _ fun b _ =>
    continuous_const.mul ((hp b).comp (continuous_withExterior D 1))

theorem plus_congr (β : ℝ) (h : ∀ i ∈ D, z i = y i) (x : Site) :
    plus β D z x = plus β D y x := by
  have he : withExterior D z 1 = withExterior D y 1 := by
    funext i
    by_cases hi : i ∈ D
    · simp [withExterior, hi, h i hi]
    · simp [withExterior, hi]
  rw [plus, plus, he]

theorem abs_plus_sub (β : ℝ) (i : Site) (hd : ∀ j, j ≠ i → z j = y j)
    (hz : ∀ j, |z j| ≤ 1) (hy : ∀ j, |y j| ≤ 1) (D : Finset Site) (x : Site) :
    |plus β D z x - plus β D y x| ≤ 24 * |β| * |z i - y i| := by
  have hb {u : Site → ℝ} (hu : ∀ j, |u j| ≤ 1) (j : Site) : |withExterior D u 1 j| ≤ 1 := by
    by_cases hj : j ∈ D <;> simp [withExterior, hj, hu j]
  have he (j : Site) (hj : j ≠ i) : withExterior D z 1 j = withExterior D y 1 j := by
    simp only [withExterior, hd j hj]
  have hl (b : Assignment D) :
      |Real.log (w β (withExterior D z 1) b) - Real.log (w β (withExterior D y 1) b)| ≤
        (6 * |β|) * |z i - y i| := by
    refine (abs_log_w_sub β he (hb hz) (hb hy) b).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    by_cases hi : i ∈ D <;> simp [withExterior, hi]
  have hu (b c : Assignment D) : |signAt b x - signAt c x| ≤ 2 := by
    simpa only [abs_signAt, one_add_one_eq_two] using abs_sub (signAt b x) (signAt c x)
  have ho := oscillation_same (u := fun b : Assignment D => signAt b x)
    (w_pos _ _) (w_pos _ _) zero_le_two (by positivity) (abs_nonneg _) hl hu
  simp only [plus, prob, ← mul_div_assoc, ← Finset.sum_div, mass]
  simp only [mul_comm (signAt _ _)]
  exact ho.trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
