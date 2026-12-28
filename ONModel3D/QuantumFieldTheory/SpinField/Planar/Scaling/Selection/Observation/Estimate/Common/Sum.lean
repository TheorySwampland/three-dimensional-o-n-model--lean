module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Magnetic

/-! Normalize the absolute shell estimate against a magnetic word or
a weighted pair. The spin term spends one inverse distance and the
product term spends two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common

open Critical NonGaussian Cover
open Thermal.Dose.Transport (magnet magnet_pos)

def maskSize (n : ℕ) (h K : ℝ) := (4096 + 12*(n:ℝ)) * (1+K/h)

def wordFee (n : ℕ) (A D Q K h : ℝ) :=
  K * maskSize n h K * (1 + 2 * (D * Real.sqrt (A * Q^(3/2:ℝ)))^n) * Q^(1/2:ℝ)

def pairFee (A D Q h : ℝ) :=
  16 * maskSize 2 h 1 * (Q + 2 * (D^2*A*Q^2))

variable {n : ℕ} {h K A D Q Z S T U V W : ℝ}

theorem maskSize_one (hh : 0 < h) (hK : 1 ≤ K) (n : ℕ) : 1 ≤ maskSize n h K :=
  one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    (le_add_of_nonneg_right (by positivity))

theorem wordFee_pos (hh : 0 < h) (hA : 0 < A) (hD : 0 < D) (hQ : 0 < Q)
    (hK : 0 < K) (n : ℕ) : 0 < wordFee n A D Q K h := by
  unfold wordFee maskSize
  positivity

theorem pairFee_pos (hh : 0 < h) (hA : 0 < A) (hD : 0 < D) (hQ : 0 < Q) :
    0 < pairFee A D Q h := by
  unfold pairFee maskSize
  positivity

theorem word_sum (hD : 0 < D) (hA : 0 < A) (hQ : 0 < Q)
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hZ : 0 ≤ Z) (hz : Z ≤ Q)
    (hu : U^2 ≤ A*Z^(3/2:ℝ)*T^2) (hv : V^2 ≤ A*Z^(3/2:ℝ)*T^2) (n : ℕ) :
    (S + (D*U)^n + (D*V)^n) * Z^(1/2:ℝ) ≤
      (1 + 2 * (D * Real.sqrt (A * Q^(3/2:ℝ)))^n) * Q^(1/2:ℝ) * (S+T^n) := by
  let M := (D * Real.sqrt (A * Q^(3/2:ℝ)))^n
  have hM : 0 ≤ M := by unfold M; positivity
  have step (x : ℝ) (hx : 0 ≤ x) (hs : x^2 ≤ A*Z^(3/2:ℝ)*T^2) :
      (D*x)^n ≤ M*T^n := by
    unfold M
    rw [← mul_pow,mul_assoc D]
    refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ hD.le) _
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact hs.trans (by gcongr)
  rw [mul_right_comm _ (Q^(1/2:ℝ))]
  refine mul_le_mul ?_ (Real.rpow_le_rpow hZ hz (by norm_num)) (by positivity) (by positivity)
  change _ ≤ (1 + 2*M)*(S+T^n)
  linarith only [step U hU hu,step V hV hv,pow_nonneg hT n,mul_nonneg hM hS]

theorem pair_sum (hA : 0 < A) (hQ : 1 ≤ Q) (hS : 0 ≤ S) (hW : 1 ≤ W)
    (hZ : 0 < Z) (hz : Z ≤ Q*W)
    (hu : U^2 ≤ A*Z^(3/2:ℝ)*T^2) (hv : V^2 ≤ A*Z^(3/2:ℝ)*T^2) :
    (S + (D*U)^2 + (D*V)^2) * Z^(1/2:ℝ) ≤
      (Q + 2 * (D^2*A*Q^2)) * (S*W + T^2 * W^2) := by
  have hq : 0 < Q := zero_lt_one.trans_le hQ
  have hw : 0 < W := zero_lt_one.trans_le hW
  have h₁ : Z^(1/2:ℝ) ≤ Q*W := by
    refine (Real.rpow_le_rpow hZ.le hz (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
    exact Real.rpow_le_self_of_one_le (one_le_mul_of_one_le_of_one_le hQ hW) (by norm_num)
  have step (x : ℝ) (hs : x^2 ≤ A*Z^(3/2:ℝ)*T^2) :
      (D*x)^2 * Z^(1/2:ℝ) ≤ (D^2*A*Q^2) * (T^2 * W^2) := by
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (sq_nonneg D))
      (by positivity)).trans ?_
    calc
      _ = (D^2*A*T^2)*(Z^(3/2:ℝ)*Z^(1/2:ℝ)) := by ring
      _ ≤ (D^2*A*T^2)*(Q*W)^2 := by
        rw [← Real.rpow_add hZ,show (3:ℝ)/2 + 1/2 = 2 by norm_num,Real.rpow_two]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hZ.le hz _) (by positivity)
      _ = _ := by ring
  linarith only [mul_le_mul_of_nonneg_left h₁ hS,step U hu,step V hv,
    show 0 ≤ Q * (T^2 * W^2) by positivity,
    show 0 ≤ D^2*A*Q^2*(S*W) by positivity]

theorem mask_square (hK : 1 ≤ K) (n : ℕ) :
    K * maskSize n h K ≤ K^2 * maskSize n h 1 := by
  have hk : 0 < K := zero_lt_one.trans_le hK
  unfold maskSize
  calc
    _ ≤ K * ((4096 + 12*(n:ℝ)) * (K+K/h)) := by gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common
end
