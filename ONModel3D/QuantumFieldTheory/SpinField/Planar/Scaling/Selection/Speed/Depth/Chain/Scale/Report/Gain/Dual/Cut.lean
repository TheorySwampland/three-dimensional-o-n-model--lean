module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Dual
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Size
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.DualCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Clipping a normalized dual test costs a cubic error in the signed pairing. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Finset Reference
open Meet (Pair)
open Meet.Clipping (direct)
open Meet.Reading (record)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine (clip_diff)

theorem mixtureMoment_clip (P : Pair) (f : P.Ω → ℝ) {T r : ℝ} (hT : 0 ≤ T) (hr : 0 ≤ r) :
    mixtureMoment P r (clip T f) ≤ mixtureMoment P r f := by
  apply sum_le_sum
  intro x hx
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (abs_clip_le hT f x) hr)
    (div_nonneg (add_nonneg (P.left x hx) (P.right x hx)) zero_le_two)

private theorem clip_error {ι : Type} (f : ι → ℝ) (x : ι) {T r : ℝ} (hT : 0 < T)
    (hr : 1 ≤ r) : |f x - clip T f x| ≤ T ^ (1 - r) * |f x| ^ r := by
  rcases le_or_gt |f x| T with h | h
  · obtain ⟨h₁, h₂⟩ := abs_le.mp h
    rw [clip, min_eq_left h₂, max_eq_right h₁, sub_self, abs_zero]
    positivity
  have hv := Real.rpow_le_rpow hT.le h.le (sub_nonneg.mpr hr)
  have hmul : T ^ (1 - r) * T ^ (r - 1) = 1 := by
    rw [← Real.rpow_add hT, show 1 - r + (r - 1) = 0 by ring, Real.rpow_zero]
  have hpow : |f x| ^ (r - 1) * |f x| = |f x| ^ r := calc
    _ = |f x| ^ (r - 1) * |f x| ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add (hT.trans h), sub_add_cancel]
  calc
    _ ≤ |f x| := clip_diff (f x) T hT.le
    _ = (T ^ (1 - r) * T ^ (r - 1)) * |f x| := by rw [hmul, one_mul]
    _ ≤ (T ^ (1 - r) * |f x| ^ (r - 1)) * |f x| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (Real.rpow_nonneg hT.le _))
        (abs_nonneg _)
    _ = _ := by rw [mul_assoc, hpow]

theorem clip_bias (P : Pair) {r d N₀ : ℝ} (hr : 1 ≤ r) (hd : 0 < d) (hd' : d ≤ 1)
    (hN : 3 ≤ N₀ * (r - 1)) (f : P.Ω → ℝ) (hf : mixtureMoment P r f ≤ 1) :
    |direct P f - direct P (clip (d ^ (-N₀)) f)| ≤ 2 * d ^ 3 := by
  let T := d ^ (-N₀)
  have hT : 0 < T := Real.rpow_pos_of_pos hd _
  have hpower : T ^ (1 - r) ≤ d ^ (3 : ℝ) := by
    change (d ^ (-N₀)) ^ (1 - r) ≤ _
    rw [← Real.rpow_mul hd.le, show -N₀ * (1 - r) = N₀ * (r - 1) by ring]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd' hN
  have hpair : |direct P f - direct P (clip T f)| ≤ 2 * T ^ (1 - r) * mixtureMoment P r f := by
    rw [direct, direct, ← sum_sub_distrib, mixtureMoment, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
    rw [← mul_sub, abs_mul]
    have hdiff : |P.p x - P.q x| ≤ P.p x + P.q x := by
      simpa only [abs_of_nonneg (P.left x hx), abs_of_nonneg (P.right x hx)] using
        abs_sub (P.p x) (P.q x)
    exact (mul_le_mul hdiff (clip_error f x hT hr) (abs_nonneg _)
      (add_nonneg (P.left x hx) (P.right x hx))).trans_eq (by ring)
  calc
    _ ≤ 2 * T ^ (1 - r) * mixtureMoment P r f := hpair
    _ ≤ 2 * T ^ (1 - r) := mul_le_of_le_one_right (by positivity) hf
    _ ≤ 2 * d ^ 3 :=
      mul_le_mul_of_nonneg_left (by simpa only [Real.rpow_ofNat] using hpower) zero_le_two

theorem distance_of_clipped_dual {A : Type} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {k : ℕ} {d D N₀ : ℝ} (hk : 2 ≤ k) (a : ℕ) (p q : Letters A)
    (hd : 0 < d) (hd' : d ≤ 1) (hN : 3 ≤ N₀ * (Real.conjExponent (k : ℝ) - 1))
    (h : ∀ n (f : (record p q (box n)).Ω → ℝ),
      mixtureMoment (record p q (box n)) (Real.conjExponent (k : ℝ)) f ≤ 1 →
      (∀ x, |f x| ≤ d ^ (-N₀)) →
      |direct (record p q (box n)) f| ≤ 2 * (1 + (n : ℝ)) ^ a * D) :
    distance k a p q ≤ D + d ^ 3 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  let r := Real.conjExponent (k : ℝ)
  have hr : 1 ≤ r := (Real.HolderConjugate.conjExponent (by linarith : 1 < (k : ℝ))).symm.lt.le
  let T := d ^ (-N₀)
  have hT : 0 ≤ T := Real.rpow_nonneg hd.le _
  apply distance_of_dual hk a p q
  intro n f hf
  let P := record p q (box n)
  have htest := h n (clip T f) ((mixtureMoment_clip P f hT (zero_le_one.trans hr)).trans hf)
    (abs_clip_le_cut hT f)
  have hb := clip_bias P hr hd hd' hN f hf
  let w := (1 + (n : ℝ)) ^ a
  have hw : 1 ≤ w := one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg n))
  change |direct P f| ≤ 2 * w * (D + d ^ 3)
  calc
    _ = |(direct P f - direct P (clip T f)) + direct P (clip T f)| := by rw [sub_add_cancel]
    _ ≤ |direct P f - direct P (clip T f)| + |direct P (clip T f)| := abs_add_le _ _
    _ ≤ 2 * d ^ 3 + 2 * w * D := add_le_add hb htest
    _ ≤ 2 * w * (D + d ^ 3) := by
      have hc := le_mul_of_one_le_left (show (0 : ℝ) ≤ 2 * d ^ 3 by positivity) hw
      nlinarith only [hc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end
