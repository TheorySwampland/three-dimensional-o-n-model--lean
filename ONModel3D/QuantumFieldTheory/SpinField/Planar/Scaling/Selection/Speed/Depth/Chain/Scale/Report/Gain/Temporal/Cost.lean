module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common logarithmic choice of the temporal depth and the spatial collar. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal

open Real

private theorem sqrt_exp_real (x : ℝ) : sqrt (exp x) = exp (x / 2) := by
  calc
    _ = sqrt (exp (x / 2) * exp (x / 2)) := by rw [← exp_add]; congr 2; ring
    _ = _ := sqrt_mul_self (exp_pos _).le

private theorem dyadic_cost {C B u x : ℝ} {k : ℕ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hu : 1 ≤ u) (hk : 4 * x ≤ log 2 * (k : ℝ)) :
    sqrt (C * sqrt (u / 2 ^ k) * B * B) ≤ sqrt C * u * exp (-x) * B := by
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have hdy : ((2 : ℝ) ^ k)⁻¹ ≤ exp (-(4 * x)) := by
    rw [← exp_log (by norm_num : (0 : ℝ) < 2), ← exp_mul_natCast, ← exp_neg]
    exact exp_le_exp.mpr (neg_le_neg hk)
  have hinner : sqrt (u / 2 ^ k) ≤ u * exp (-(2 * x)) := calc
    _ = sqrt u * sqrt (((2 : ℝ) ^ k)⁻¹) := by rw [div_eq_mul_inv, sqrt_mul hu₀]
    _ ≤ u * sqrt (exp (-(4 * x))) := mul_le_mul
      (sqrt_le_self_iff.mpr (Or.inr hu)) (sqrt_le_sqrt hdy) (sqrt_nonneg _) hu₀
    _ = _ := by rw [sqrt_exp_real, show -(4 * x) / 2 = -(2 * x) by ring]
  calc
    _ ≤ sqrt (C * (u * exp (-(2 * x))) * B * B) :=
      sqrt_le_sqrt (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner hC) hB) hB)
    _ = sqrt C * sqrt u * exp (-x) * B := by
      rw [show C * (u * exp (-(2 * x))) * B * B = C * u * exp (-(2 * x)) * (B * B) by ring,
        sqrt_mul' _ (mul_nonneg hB hB), sqrt_mul' _ (exp_pos _).le,
        sqrt_mul hC, sqrt_mul_self hB, sqrt_exp_real, show -(2 * x) / 2 = -x by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sqrt_le_self_iff.mpr (Or.inr hu)) (sqrt_nonneg _)) (exp_pos _).le) hB

/-- The temporal depth is uniform in the radius of the test. -/
theorem cost {C C' c : ℝ} (hC : 0 < C) (hC' : 0 < C') (hc : 0 < c) (N₀ a : ℕ) :
    ∃ C₀ > (0 : ℝ), ∀ d : ℝ, 0 < d → d ≤ 1 → ∃ k : ℕ,
      ((k + 1 : ℕ) : ℝ) ≤ C₀ * (1 - log d) ∧
      ∀ N : ℕ, ∃ s : ℕ, N + 16 ≤ s ∧
        (s : ℝ) ≤ C₀ * (1 + (N : ℝ) + (1 - log d)) ∧
        let B := 2 * d ^ (-(N₀ : ℝ))
        sqrt (C * sqrt (((N : ℝ) + 1) / 2 ^ k) * B * B) +
          ((k + 1 : ℕ) : ℝ) * (C' * (1 + (s : ℝ)) * exp (-(c * ((s : ℝ) - N))) * B) ≤
          (1 + (N : ℝ)) ^ 2 * d ^ a := by
  let m : ℝ := (N₀ : ℝ) + (a : ℝ) + 2
  let kScale := 4 * m / log 2
  let sScale := 16 + (m + 2) / c
  let A₁ := 2 * sqrt C
  let A₂ := 2 * (kScale + 2) * C' * (sScale + 2)
  let A := A₁ + A₂
  let C₀ := (A + 1) * (kScale + sScale + 3)
  have hlog := log_pos (by norm_num : (1 : ℝ) < 2)
  have hm : 0 < m := by unfold m; positivity
  have hkScale : 0 < kScale := by unfold kScale; positivity
  have hsScale : 16 ≤ sScale := le_add_of_nonneg_right (div_nonneg (by positivity) hc.le)
  have hsScale₀ : 0 ≤ sScale := by linarith only [hsScale]
  have hA₁ : 0 ≤ A₁ := by unfold A₁; positivity
  have hA₂ : 0 ≤ A₂ := by unfold A₂; positivity
  have hA : 0 ≤ A := add_nonneg hA₁ hA₂
  have hC₀k : (A + 1) * (kScale + 2) ≤ C₀ :=
    mul_le_mul_of_nonneg_left (by linarith only [hsScale₀]) (by positivity)
  have hC₀s : (A + 1) * (sScale + 1) ≤ C₀ :=
    mul_le_mul_of_nonneg_left (by linarith only [hkScale]) (by positivity)
  have hC₀ : 1 ≤ C₀ := by
    unfold C₀
    nlinarith only [hA, mul_nonneg hA (by linarith only [hkScale, hsScale] :
      0 ≤ kScale + sScale + 3), hkScale, hsScale]
  refine ⟨C₀, zero_lt_one.trans_le hC₀, fun d hd hd₁ => ?_⟩
  let L := 1 - log d
  let T := A + L
  let B := 2 * d ^ (-(N₀ : ℝ))
  have hL : 1 ≤ L := by unfold L; linarith only [log_nonpos hd.le hd₁]
  have hT : 1 ≤ T := by unfold T; linarith only [hA, hL]
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  have hTupper : T ≤ (A + 1) * L := by
    unfold T
    nlinarith only [mul_nonneg hA (sub_nonneg.mpr hL)]
  have hB : 0 ≤ B := by unfold B; exact mul_nonneg zero_le_two (rpow_nonneg hd.le _)
  have hBupper : B ≤ 2 * exp ((N₀ : ℝ) * T) := by
    unfold B
    rw [rpow_def_of_pos hd]
    apply mul_le_mul_of_nonneg_left _ zero_le_two
    apply exp_le_exp.mpr
    unfold T L
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) N₀) (show 0 ≤ A + 1 by positivity)]
  let k := ⌈kScale * T⌉₊
  have hklow : 4 * (m * T) ≤ log 2 * (k : ℝ) := calc
    _ = (4 * m / log 2 * log 2) * T := by rw [div_mul_cancel₀ _ hlog.ne']; ring
    _ = log 2 * (kScale * T) := by unfold kScale; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hlog.le
  have hkupper : ((k + 1 : ℕ) : ℝ) ≤ (kScale + 2) * T := by
    have hkraw : (k : ℝ) < kScale * T + 1 := Nat.ceil_lt_add_one (mul_nonneg hkScale.le hT₀)
    push_cast
    linarith only [hkraw, hT]
  refine ⟨k, ?_, ?_⟩
  · exact hkupper.trans (by
      calc
        _ ≤ (kScale + 2) * ((A + 1) * L) :=
          mul_le_mul_of_nonneg_left hTupper (by positivity)
        _ = ((A + 1) * (kScale + 2)) * L := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hC₀k (zero_le_one.trans hL))
  intro N
  let j := ⌈sScale * T⌉₊
  let s := N + j
  let u := (N : ℝ) + 1
  have hu : 1 ≤ u := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have hjlow : sScale * T ≤ (j : ℝ) := Nat.le_ceil _
  have hjupper : (j : ℝ) < sScale * T + 1 := Nat.ceil_lt_add_one (mul_nonneg hsScale₀ hT₀)
  have hslow : N + 16 ≤ s := by
    apply Nat.add_le_add_left
    have h := hsScale.trans ((le_mul_of_one_le_right hsScale₀ hT).trans hjlow)
    exact_mod_cast h
  have hsupper : (s : ℝ) ≤ C₀ * (1 + (N : ℝ) + L) := by
    have hj : (j : ℝ) ≤ C₀ * L := calc
      _ ≤ (sScale + 1) * T := by linarith only [hjupper, hT]
      _ ≤ (sScale + 1) * ((A + 1) * L) :=
        mul_le_mul_of_nonneg_left hTupper (by positivity)
      _ = ((A + 1) * (sScale + 1)) * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC₀s (zero_le_one.trans hL)
    unfold s
    push_cast
    exact (add_le_add (le_mul_of_one_le_left (Nat.cast_nonneg N) hC₀) hj).trans
      (by rw [mul_add, mul_add]; linarith only [zero_lt_one.trans_le hC₀])
  refine ⟨s, hslow, hsupper, ?_⟩
  have hgap : (m + 2) * T ≤ c * ((s : ℝ) - N) := by
    have he : c * sScale = 16 * c + (m + 2) := by unfold sScale; field_simp
    have hj' := mul_le_mul_of_nonneg_left hjlow hc.le
    rw [← mul_assoc, he, add_mul] at hj'
    unfold s
    push_cast
    nlinarith only [hj', mul_nonneg hc.le hT₀]
  have hsprod : 1 + (s : ℝ) ≤ (sScale + 2) * u * T := by
    have hTu := le_mul_of_one_le_left hT₀ hu
    have huT := le_mul_of_one_le_right hu₀ hT
    have hss := mul_le_mul_of_nonneg_left hTu hsScale₀
    have h1uT := hT.trans hTu
    unfold s u
    push_cast
    dsimp [u] at hss huT h1uT
    linarith only [hjupper, hss, huT, h1uT]
  have h₁ : sqrt (C * sqrt (u / 2 ^ k) * B * B) ≤ A₁ * u * exp (-(m * T) + (N₀ : ℝ) * T) := calc
    _ ≤ sqrt C * u * exp (-(m * T)) * B := dyadic_cost hC.le hB hu hklow
    _ ≤ sqrt C * u * exp (-(m * T)) * (2 * exp ((N₀ : ℝ) * T)) :=
      mul_le_mul_of_nonneg_left hBupper (by positivity)
    _ = _ := by rw [exp_add]; unfold A₁; ring
  have hTexp : T ≤ exp T := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp T)
  have hT₂ : T ^ 2 ≤ exp (2 * T) := by
    rw [two_mul, exp_add, ← pow_two]
    exact pow_le_pow_left₀ hT₀ hTexp _
  have h₂ : ((k + 1 : ℕ) : ℝ) * (C' * (1 + (s : ℝ)) * exp (-(c * ((s : ℝ) - N))) * B) ≤
      A₂ * u * exp (-(m * T) + (N₀ : ℝ) * T) := calc
    _ ≤ ((kScale + 2) * T) * (C' * ((sScale + 2) * u * T) *
        exp (-((m + 2) * T)) * (2 * exp ((N₀ : ℝ) * T))) := by gcongr
    _ = A₂ * u * (T ^ 2 * (exp (-((m + 2) * T)) * exp ((N₀ : ℝ) * T))) := by
      unfold A₂
      ring
    _ ≤ A₂ * u * (exp (2 * T) * (exp (-((m + 2) * T)) * exp ((N₀ : ℝ) * T))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT₂ (by positivity)) (by positivity)
    _ = _ := by rw [← exp_add, ← exp_add]; congr 2; ring
  have hAbs : A * exp (-(2 * T)) ≤ 1 := calc
    _ ≤ exp (2 * T) * exp (-(2 * T)) :=
      mul_le_mul_of_nonneg_right
        (by have hAT : A ≤ T := le_add_of_nonneg_right (zero_le_one.trans hL)
            linarith only [hAT, hT, add_one_le_exp (2 * T)]) (exp_pos _).le
    _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have htarget : exp (-((a : ℝ) * T)) ≤ d ^ a := by
    rw [← rpow_natCast, rpow_def_of_pos hd]
    apply exp_le_exp.mpr
    unfold T L
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (show 0 ≤ A + 1 by positivity)]
  change sqrt (C * sqrt (u / 2 ^ k) * B * B) +
      ((k + 1 : ℕ) : ℝ) * (C' * (1 + (s : ℝ)) * exp (-(c * ((s : ℝ) - N))) * B) ≤
        (1 + (N : ℝ)) ^ 2 * d ^ a
  rw [show 1 + (N : ℝ) = u from add_comm _ _]
  calc
    _ ≤ A * u * exp (-(m * T) + (N₀ : ℝ) * T) := by
      unfold A
      rw [add_mul, add_mul]
      exact add_le_add h₁ h₂
    _ = u * (A * exp (-(2 * T))) * exp (-((a : ℝ) * T)) := by
      rw [show -(m * T) + (N₀ : ℝ) * T = -(2 * T) + -((a : ℝ) * T) by unfold m; ring, exp_add]
      ring
    _ ≤ u * exp (-((a : ℝ) * T)) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hAbs hu₀) (exp_pos _).le
    _ ≤ _ := mul_le_mul
      (by rw [pow_two]; exact le_mul_of_one_le_right hu₀ hu) htarget (exp_pos _).le (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal
end
