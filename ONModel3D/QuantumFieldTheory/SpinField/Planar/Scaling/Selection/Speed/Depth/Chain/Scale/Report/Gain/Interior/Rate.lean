module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spatial margins and the rate of the single-step interior error. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior

open Filter Real

theorem rate {C c C₀ : ℝ} (hC : 0 < C) (hc : 0 < c) (hC₀ : 0 < C₀) (N₀ a : ℕ) :
    ∃ H ≥ (1 : ℝ), ∀ {d : ℝ}, 0 < d → d ≤ 1 → ∀ (N s : ℕ) (t : ℝ),
      0 ≤ t → t ≤ C₀ * (1 - log d) → H * (1 + (N : ℝ) + (1 - log d)) ≤ (s : ℝ) →
      let m := s / 4
      let n := s / 2
      N ≤ m ∧ m + 16 ≤ n ∧
        (s : ℝ) / 8 ≤ (m : ℝ) - (N : ℝ) ∧ (s : ℝ) / 8 ≤ (n : ℝ) - (m : ℝ) ∧
        t * (C * (1 + t) * (1 + (s : ℝ)) ^ (a + 1) *
          exp (-(c * ((s : ℝ) / 8))) * d ^ (-(N₀ : ℝ))) ≤ d ^ 2 := by
  let β := c / 16
  let K := C₀ * C * (1 + C₀) * (2 : ℝ) ^ (a + 1)
  have hβ : 0 < β := by unfold β; positivity
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨S, hS⟩ := eventually_atTop.mp
    ((isLittleO_pow_exp_pos_mul_atTop (a + 3) hβ).bound (inv_pos.mpr hK))
  let b := (N₀ : ℝ) + 2
  let H := max 64 (max S (b / β))
  have hH : 64 ≤ H := le_max_left _ _
  have hH₁ : 1 ≤ H := le_trans (by norm_num) hH
  have hH₀ : 0 ≤ H := zero_le_one.trans hH₁
  have hSH : S ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hbH : b ≤ β * H := by
    rw [mul_comm β H]
    exact (div_le_iff₀ hβ).mp ((le_max_right S (b / β)).trans (le_max_right _ _))
  refine ⟨H, hH₁, fun {d} hd hd₁ N s t ht ht' hs => ?_⟩
  let L := 1 - log d
  let x := (s : ℝ)
  have hL : 1 ≤ L := by unfold L; linarith only [log_nonpos hd.le hd₁]
  have hbase : 0 ≤ 1 + (N : ℝ) + L := by linarith only [Nat.cast_nonneg (α := ℝ) N, hL]
  have hx64 : 64 * (1 + (N : ℝ) + L) ≤ x :=
    (mul_le_mul_of_nonneg_right hH hbase).trans hs
  have hxN : 8 * N + 64 ≤ s := by
    have hr : 8 * (N : ℝ) + 64 ≤ x := by
      linarith only [hx64, Nat.cast_nonneg (α := ℝ) N, hL]
    unfold x at hr
    exact_mod_cast hr
  have hHL : H * L ≤ x :=
    (mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) N]) hH₀).trans hs
  have hxH : H ≤ x := (le_mul_of_one_le_right hH₀ hL).trans hHL
  have hx : 1 ≤ x := hH₁.trans hxH
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  let m := s / 4
  let n := s / 2
  have hm : N ≤ m := by unfold m; omega
  have hn : m + 16 ≤ n := by unfold m n; omega
  have hmGap : x / 8 ≤ (m : ℝ) - (N : ℝ) := by
    rw [← Nat.cast_sub hm, div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
    have h : s ≤ (m - N) * 8 := by unfold m; omega
    unfold x
    exact_mod_cast h
  have hnGap : x / 8 ≤ (n : ℝ) - (m : ℝ) := by
    rw [← Nat.cast_sub (show m ≤ n by omega), div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
    have h : s ≤ (n - m) * 8 := by unfold m n; omega
    unfold x
    exact_mod_cast h
  refine ⟨hm, hn, hmGap, hnGap, ?_⟩
  have hLx : L ≤ x := (le_mul_of_one_le_left (zero_le_one.trans hL) hH₁).trans hHL
  have htx : t ≤ C₀ * x := ht'.trans (mul_le_mul_of_nonneg_left hLx hC₀.le)
  have htone : 1 + t ≤ (1 + C₀) * x := by linarith only [hx, htx]
  have hamp : t * (C * (1 + t) * (1 + x) ^ (a + 1)) ≤ K * x ^ (a + 3) := calc
    _ ≤ (C₀ * x) * (C * ((1 + C₀) * x) * (2 * x) ^ (a + 1)) := by
      gcongr
      linarith only [hx]
    _ = _ := by
      unfold K
      rw [mul_pow, show a + 3 = (a + 1) + 2 by omega, pow_add x (a + 1) 2, pow_two]
      ring
  have hpoly := hS x (hSH.trans hxH)
  change ‖x ^ (a + 3)‖ ≤ K⁻¹ * ‖exp (β * x)‖ at hpoly
  rw [Real.norm_of_nonneg (pow_nonneg hx₀ _), Real.norm_of_nonneg (exp_pos _).le] at hpoly
  have hAbs : K * x ^ (a + 3) * exp (-(β * x)) ≤ 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul]
    exact (mul_le_mul_of_nonneg_left hpoly hK.le).trans_eq
      (by rw [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul])
  have hbx : b * L ≤ β * x := calc
    _ ≤ (β * H) * L := mul_le_mul_of_nonneg_right hbH (zero_le_one.trans hL)
    _ = β * (H * L) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hHL hβ.le
  have hrem : exp (-(β * x)) * d ^ (-(N₀ : ℝ)) ≤ d ^ 2 := by
    rw [rpow_def_of_pos hd, ← exp_add, ← rpow_natCast, rpow_def_of_pos hd, exp_le_exp]
    push_cast
    unfold b L at hbx
    nlinarith only [hbx, Nat.cast_nonneg (α := ℝ) N₀]
  change t * (C * (1 + t) * (1 + x) ^ (a + 1) * exp (-(c * (x / 8))) * d ^ (-(N₀ : ℝ))) ≤ d ^ 2
  calc
    _ = (t * (C * (1 + t) * (1 + x) ^ (a + 1)) * exp (-(β * x))) *
          (exp (-(β * x)) * d ^ (-(N₀ : ℝ))) := by
      rw [show -(c * (x / 8)) = -(β * x) + -(β * x) by unfold β; ring, exp_add]
      ring
    _ ≤ _ := (mul_le_of_le_one_left (by positivity)
      ((mul_le_mul_of_nonneg_right hamp (exp_pos _).le).trans hAbs)).trans hrem

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior
end
