module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Damage.Definition

/-! Each loss is the sum of three logarithmic comparisons. Completing
squares leaves the old radii and counts, and the fresh logarithms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Damage

open Finset Four.Stream
open Leaf (Side)
open Five.Angular (Z F)
open Moderate.Exchange (tableGain)

variable {N : ℕ+} {V E : Type} {m : ℕ} {C R s : ℝ} {I : Finset E}

def loss (r T a b : ℝ) := |a| + (r + |b|) + (T + 1)

variable {K r T a b : ℝ}

theorem loss_nonneg (hr : 0 ≤ r) (hT : 0 ≤ T) (a b : ℝ) :
    0 ≤ loss r T a b := by
  unfold loss
  positivity

theorem total_square (K r T a b : ℝ) :
    (K + loss r T a b)^2 ≤ 8 * ((1 + K^2 + r^2 + T^2) + (a^2 + b^2)) := by
  have h (x y : ℝ) : (x+y)^2 ≤ 2 * (x^2 + y^2) := by
    nlinarith only [sq_nonneg (x-y)]
  have h₁ := h (1+K) (r+T)
  have h₂ := h |a| |b|
  rw [sq_abs, sq_abs] at h₂
  unfold loss
  linarith only [h 1 K, h r T, h₁, h₂, h (1+K+(r+T)) (|a|+|b|), sq_nonneg a, sq_nonneg b]

theorem mixed_le (hs : 0 < s) (hC : 0 ≤ C) (hK : 0 ≤ K) (hr : 0 ≤ r) (hT : 0 ≤ T)
    (a b : ℝ) :
    (2*K + T/s) * loss r T a b + (2*C + r*T) + (2/s + T/s) ≤
      scale C s * ((1 + K^2 + r^2 + T^2) + (a^2 + b^2)) := by
  let L := 1 + C + 1/s
  let S := K + loss r T a b
  have hs' : 0 ≤ 1/s := by positivity
  have hL : 1 ≤ L := by unfold L; linarith
  have hS : 1 ≤ S := by
    unfold S loss
    linarith only [hr, hT, hK, abs_nonneg a, abs_nonneg b]
  have hL₀ := zero_le_one.trans hL
  have hS₀ := zero_le_one.trans hS
  have hu : S ≤ S^2 := by nlinarith only [hS]
  have hk : K ≤ S := le_add_of_nonneg_right (loss_nonneg hr hT a b)
  have hd : loss r T a b ≤ S := le_add_of_nonneg_left hK
  have ht : T ≤ S := by
    unfold S loss
    linarith only [hr, hK, abs_nonneg a, abs_nonneg b]
  have hR : r ≤ S := by
    unfold S loss
    linarith only [hT, hK, abs_nonneg a, abs_nonneg b]
  have ht' : T/s ≤ L * S := by
    rw [show T/s = 1/s*T by ring]
    exact mul_le_mul (by unfold L; linarith only [hC]) ht hT hL₀
  have hkt : 2*K + T/s ≤ 3 * (L*S) := by
    linarith only [ht', hk, le_mul_of_one_le_left hS₀ hL]
  have h₁ : (2*K + T/s) * loss r T a b ≤ 3 * (L*S^2) := by
    refine (mul_le_mul hkt hd (loss_nonneg hr hT _ _) (by positivity)).trans_eq ?_
    ring

  have h₂ : 2*C + 2/s ≤ 2 * (L*S^2) := by
    have hyp := le_mul_of_one_le_right hL₀ (hS.trans hu)
    unfold L at hyp ⊢
    rw [show 2/s = 2*(1/s) by ring]
    linarith only [hyp]
  have h₃ : r*T ≤ L*S^2 := by
    refine (mul_le_mul hR ht hT hS₀).trans ?_
    rw [← sq]
    exact le_mul_of_one_le_left (sq_nonneg _) hL
  have h₄ : T/s ≤ L*S^2 := ht'.trans (mul_le_mul_of_nonneg_left hu hL₀)
  calc
    _ ≤ 8 * (L*S^2) := by linarith only [h₁,h₂,h₃,h₄, mul_nonneg hL₀ (sq_nonneg S)]
    _ ≤ 8 * (L^2 * (8 * ((1 + K^2 + r^2 + T^2) + (a^2 + b^2)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (by nlinarith only [hL]) (total_square K r T a b)
        (sq_nonneg S) (sq_nonneg L)) (by norm_num)
    _ = _ := by unfold scale L; ring

theorem row_le {D k k' T' : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hD : D ≤ K + T/s) (hr : 0 ≤ r) (hT : 0 ≤ T) (hT' : 0 ≤ T')
    (hU : T' ≤ 2) (hk : 0 ≤ k) (hk' : 0 ≤ k') (hu : k ≤ r*T) (hu' : k' ≤ 2*C)
    (a b : ℝ) :
    (K * loss r T a b + |k' - k|) + (D * loss r T a b + |T'/s - T/s|) ≤
      scale C s * ((1 + K^2 + r^2 + T^2) + (a^2 + b^2)) := by
  have hlo : |k' - k| ≤ 2*C + r*T := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hk', abs_of_nonneg hk]
    exact add_le_add hu' hu
  have hhi : |T'/s - T/s| ≤ 2/s + T/s := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (div_nonneg hT' hs.le), abs_of_nonneg (div_nonneg hT hs.le)]
    exact add_le_add_left (div_le_div_of_nonneg_right hU hs.le) _
  refine le_trans ?_ (mixed_le hs hC hK hr hT a b)
  linarith only [hlo, hhi, mul_le_mul_of_nonneg_right hD (loss_nonneg hr hT a b)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Damage
end
