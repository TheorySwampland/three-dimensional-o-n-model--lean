module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation.Cost
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation.Cost
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Allow an arbitrarily prescribed logarithmic annulus before the
finite prediction cutoff. The test radius may vary without bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal

open Real

theorem margin {H : ℝ} (hH : 1 ≤ H) :
    ∃ δ > (0:ℝ), δ ≤ 1 ∧ ∀ d : ℝ, 0 < d → d ≤ δ → ∀ N : ℕ,
      ∃ M : ℕ, N ≤ M ∧ H * (1 + (N:ℝ) + (1-log d)) ≤ M ∧
        1 + (M:ℝ) + (1-log d) ≤ (H+3) * (1 + (N:ℝ) + (1-log d)) ∧
        d * (1+(M:ℝ))^2 ≤ (1+(N:ℝ))^2 := by
  obtain ⟨K,hK,hlog⟩ := Variation.log_power 1
  have hH₀ := zero_lt_one.trans_le hH
  obtain ⟨δ,hδ,hδ',ht⟩ := Gain.small_power (by norm_num : (0:ℝ)<3/4)
    (by positivity : 0 < (2*(H+2))^2*K) (by norm_num : (0:ℝ)<1)
  refine ⟨δ,hδ,hδ',fun d hd hd' N => ?_⟩
  let u := 1+(N:ℝ)
  let L := 1-log d
  let M := ⌈H*(u+L)⌉₊
  have hu : 1 ≤ u := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hL : 1 ≤ L := by unfold L; linarith only [log_nonpos hd.le (hd'.trans hδ')]
  have hu' := zero_lt_one.trans_le hu
  have hL' := zero_lt_one.trans_le hL
  have hM : H*(u+L) ≤ M := Nat.le_ceil _
  have hM' : (M:ℝ) < H*(u+L)+1 := Nat.ceil_lt_add_one (by positivity)
  have hN : N ≤ M := by
    apply (Nat.cast_le (α := ℝ)).mp
    refine le_trans ?_ ((le_mul_of_one_le_left (by positivity : 0 ≤ u+L) hH).trans hM)
    dsimp [u]; linarith only [hL]
  refine ⟨M,hN,hM,?_,?_⟩
  · change 1+(M:ℝ)+L ≤ (H+3)*(u+L)
    linarith only [hM',hu,hL]
  have huL : u+L ≤ 2*(u*L) := by
    linarith only [le_mul_of_one_le_right hu'.le hL,le_mul_of_one_le_left hL'.le hu]
  have hi : 1+(M:ℝ) ≤ 2*(H+2)*u*L := by
    linarith only [hM',hu,hL,mul_le_mul_of_nonneg_left huL (show 0 ≤ H+2 by positivity)]
  have hpow : L^2*d ≤ K*d^(3/4:ℝ) := by
    apply (mul_le_mul_iff_of_pos_right hd).mp
    calc
      _ = L^2*d^2 := by ring
      _ ≤ K*d^(7/4:ℝ) := hlog hd (hd'.trans hδ')
      _ = _ := by rw [show (7/4:ℝ) = 3/4+1 by norm_num,rpow_add hd,rpow_one,mul_assoc]
  calc
    _ ≤ d * (2*(H+2)*u*L)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hi _) hd.le
    _ = u^2 * ((2*(H+2))^2 * (L^2*d)) := by ring
    _ ≤ u^2 * ((2*(H+2))^2 * (K*d^(3/4:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (sq_nonneg _)) (sq_nonneg _)
    _ ≤ u^2 := mul_le_of_le_one_right (sq_nonneg _) (by rw [← mul_assoc]; exact ht d hd hd')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal
