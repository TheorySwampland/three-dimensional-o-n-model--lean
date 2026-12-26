module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed.Small
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed.Algebra
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price.Product

/-! Uniform accounting for a side of a block. Ordinary volume is counted once per endpoint,
and one additional volume per independently summed coarse endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed

open Finset

variable {W Y B : ℝ} {n d t : ℕ}

/-- The one-end factor including the position volume. -/
def unit (W Y : ℝ) : ℝ := W^3 * Y^2

/-- The additional volume for a coarse endpoint. -/
def volume (W : ℝ) : ℝ := (3*W)^3

/-- The squared mixed norm budget. -/
def bill (B W Y : ℝ) (n d t : ℕ) : ℝ :=
  ((B*n)^7000 * unit W Y)^d * volume W ^ t

theorem bill_nonneg (hW : 0 ≤ W) : 0 ≤ bill B W Y n d t := by
  unfold bill unit volume
  positivity

theorem base_le {C : ℝ} (hW : 0 ≤ W) (hC : 1 ≤ C) (hB : C ≤ B) :
    (((n:ℝ)^3488 * Y)^d)^2 * ((3*W)^(3*t) * ((C*n)^(6*d) * W^(3*d))) ≤
      ((B*n)^6982 * unit W Y)^d * volume W^t := by
  have hb := hC.trans hB
  have h₁ : (n:ℝ) ≤ B*n := le_mul_of_one_le_left (by positivity) hb
  have h₂ := mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (α := ℝ) n)
  have he : (((n:ℝ)^3488 * Y)^d)^2 * ((3*W)^(3*t) * ((C*n)^(6*d) * W^(3*d))) =
      ((n:ℝ)^(6976*d) * (C*n)^(6*d)) * ((unit W Y)^d * volume W^t) := by
    rw [unit, volume, mul_pow _ Y, mul_pow, mul_pow (W^3), ← pow_mul, ← pow_mul, ← pow_mul,
      ← pow_mul, ← pow_mul, ← pow_mul]
    ring
  rw [he]
  conv_rhs => rw [mul_pow _ (unit W Y), ← pow_mul, mul_assoc, show 6982*d = 6976*d+6*d by omega, pow_add]
  have hu : 0 ≤ unit W Y := by unfold unit; positivity
  have hv : 0 ≤ volume W := by unfold volume; positivity
  gcongr

theorem short_le {C : ℝ} (hW : 0 ≤ W) (hC : 1 ≤ C) (hB : C ≤ B) (hn : 1 ≤ n) :
    3456 * (3*W)^(3*t) * (C*n)^(3006*d) * (Y^(2*d) * W^(3*d)) ≤
      3456 * (((B*n)^6982 * unit W Y)^d * volume W^t) := by
  have hb := hC.trans hB
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₁ : 1 ≤ B*n := one_le_mul_of_one_le_of_one_le hb hn'
  have h₂ : (C*n)^(3006*d) ≤ (B*n)^(6982*d) :=
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hB (by positivity)) _).trans
      (pow_le_pow_right₀ h₁ (by omega))
  have he : Y^(2*d) * W^(3*d) = (unit W Y)^d := by
    rw [unit, mul_pow, ← pow_mul, ← pow_mul, mul_comm]
  rw [he, pow_mul (3*W), mul_pow _ (unit W Y), ← pow_mul (B*n) 6982 d]
  have hu : 0 ≤ unit W Y := by unfold unit; positivity
  have hv : 0 ≤ volume W := by unfold volume; positivity
  refine le_trans ?_ (le_of_eq (by
    show 3456 * ((3 * W)^3)^t * (B*n)^(6982*d) * (unit W Y)^d = _
    unfold volume
    ring))
  gcongr

theorem combine_le {u v : ℝ} (hB : 1 ≤ B)
    (hn : 2 ≤ n) (he : d = 0 → v = 0)
    (h₁ : u^2 ≤ ((B*n)^6982 * unit W Y)^d * volume W^t)
    (h₂ : v^2 ≤ 3456 * (((B*n)^6982 * unit W Y)^d * volume W^t)) :
    (u+v)^2 ≤ bill B W Y n d t := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [he rfl, add_zero, bill, pow_zero]
    simpa using h₁
  let S := ((B*n)^6982 * unit W Y)^d * volume W^t
  have hS : 0 ≤ S := (sq_nonneg _).trans h₁
  have h₃ : (u+v)^2 ≤ 6914 * S := by
    change u^2 ≤ S at h₁
    change v^2 ≤ 3456 * S at h₂
    nlinarith [sq_nonneg (u-v)]
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₄ : (2:ℝ) ≤ B*n := hn'.trans (le_mul_of_one_le_left (by linarith) hB)
  have h₅ : 6914 ≤ ((B*n)^18)^d :=
    (show (6914:ℝ) ≤ 2^18 by norm_num).trans
      ((pow_le_pow_left₀ (by norm_num) h₄ _).trans
        (le_self_pow₀ (one_le_pow₀ (by linarith)) hd.ne'))
  refine h₃.trans ((mul_le_mul_of_nonneg_right h₅ hS).trans_eq ?_)
  conv_rhs => rw [bill, show 7000 = 18 + (6982:ℕ) by norm_num, pow_add, mul_assoc,
    mul_pow ((B*n)^18)]
  unfold S
  rw [mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed
end
