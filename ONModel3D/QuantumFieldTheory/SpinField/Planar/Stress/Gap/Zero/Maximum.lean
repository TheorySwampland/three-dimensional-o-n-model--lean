module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Degree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Decay

/-!
# Excluding late prediction maxima

If every shrinking insertion of degree `p` vanishes at its final wall,
a positive maximum of the weighted prediction cannot occur arbitrarily
far from the support. Normalizing at a putative maximum would give a
shrinking sequence with final predictions identically one.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Construction Filter
open scoped Topology

variable {c : Part} {p : ℝ}

/-- Vanishing for the entire cubic sector, with no restriction on
the magnetic readings of the insertion. -/
def ZeroAt (c : Part) (p : ℝ) : Prop :=
  ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ Z : Local c n, Z.Degree p →
    Tendsto (fun j => prediction (Z.X j) (n j)) atTop (𝓝 0)

namespace ZeroAt

theorem unit (h : ZeroAt c p) :
    ∃ K : ℕ, 0 < K ∧ ∀ q : Sample c (p - 3), K * q.r ≤ q.n →
      prediction q.insertion q.n < 1 := by
  by_contra! hf
  choose q hq hb using fun j : ℕ => hf (j + 1) (Nat.succ_pos _)
  have hs : Shrinks q := by
    intro K
    filter_upwards [eventually_ge_atTop K] with j hj
    exact (Nat.mul_le_mul_right (q j).r (hj.trans (Nat.le_succ j))).trans (hq j)
  have hd := hs.degree
  rw [show 3 + (p - 3) = p by ring] at hd
  have hz := h _ hs.grows hs.insertion hd
  obtain ⟨j, hj⟩ := (hz.eventually_lt_const zero_lt_one).exists
  exact hj.not_ge (hb j)

theorem final_maximum (h : ZeroAt c p) :
    ∃ K : ℕ, 0 < K ∧ ∀ r : ℕ, 0 < r → ∀ k : ℕ, K * r ≤ k →
      ∀ X : Observable, Admissible c X → DependsOn X (box r : Set Site) →
      PredictionBound (p - 3) r k X ((k : ℝ) ^ 3 * prediction X k) →
      prediction X k = 0 := by
  obtain ⟨K, hK, hk⟩ := h.unit
  refine ⟨K, hK, ?_⟩
  intro r hr k hkr X hX hs hm
  by_contra hn
  have hpos := lt_of_le_of_ne (prediction_nonneg X k) (Ne.symm hn)
  have hrk := (Nat.le_mul_of_pos_left r hK).trans hkr
  have hk₀ : 0 < (k : ℝ) := Nat.cast_pos.mpr (hr.trans_le hrk)
  let L := (k : ℝ) ^ 3 * prediction X k
  have hL : 0 < L := mul_pos (pow_pos hk₀ 3) hpos
  have hu : PredictionBound (p - 3) r k (L⁻¹ • X) 1 := by
    exact (hm.smul L⁻¹).mono ((congrArg (· * L) (abs_of_pos (inv_pos.mpr hL))).trans
      (inv_mul_cancel₀ hL.ne')).le
  let q : Sample c (p - 3) :=
    ⟨r, k, k, L⁻¹ • X, hr, hrk, le_rfl, by omega, hX.smul _, support_smul hs _, hu⟩
  have he := hk q hkr
  rw [Sample.insertion_prediction] at he
  change (k : ℝ) ^ 3 * prediction (L⁻¹ • X) k < 1 at he
  rw [prediction_smul, abs_of_pos (inv_pos.mpr hL), mul_left_comm] at he
  exact he.ne (inv_mul_cancel₀ hL.ne')

/-- The same weighted envelope attenuates by precisely the ratio of
the endpoint weights. No unknown coefficient or reference is required. -/
theorem elimination (h : ZeroAt c p) :
    UniformElimination (Admissible c) (fun _ => 0) 0 (p - 3) (p - 3) := by
  obtain ⟨K, hK, hk⟩ := h.final_maximum
  refine ⟨1, one_pos, K, hK, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with r hr t ht X hX hs M hm n hn
  have hrt := (Nat.le_mul_of_pos_left r hK).trans ht
  obtain ⟨k, hrk, hkn, hh⟩ := PredictionBound.exists_max (p - 3) X (hrt.trans hn)
  rw [zero_smul, sub_zero, one_mul]
  refine hh.mono ?_
  rcases le_total k t with hkt | htk
  · exact hm.earlier (hr.trans_le hrt) n k hrk hkt
  have hlast := PredictionBound.prefix_last (hr.trans_le hrk) hkn hh
  rw [hk r hr k (ht.trans htk) X hX hs hlast, mul_zero, mul_zero]
  exact mul_nonneg (by positivity) hm.nonneg

end ZeroAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
