module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Clip.Rate
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cubic translation counts preserve an exponential tail in the layer sum. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Real
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

theorem tail_bound {d : ℝ} (hd : 0 < d) :
    ∃ C > (0 : ℝ), ∀ {D : ℝ} {u : ℕ → ℝ}, 0 ≤ D → (∀ r, 0 ≤ u r) →
      Summable (fun r : ℕ => exp (d * (r : ℝ)) * u r) →
      (∑' r : ℕ, exp (d * (r : ℝ)) * u r) ≤ D →
      ∀ {m n : ℕ}, m ≤ n →
        (∑ r ∈ range (n / 16 + 1), ((box (3 * n / 4)).card : ℝ) * u r) ≤
          8 * D * (1 + (n : ℝ)) ^ 3 ∧
        (Summable fun j : ℕ =>
          let r := j + (n / 16 + 1)
          ((box (m + r)).card : ℝ) * u r) ∧
        (∑' j : ℕ, let r := j + (n / 16 + 1); ((box (m + r)).card : ℝ) * u r) ≤
          C * D * exp (-(d / 32 * (n : ℝ))) := by
  let B := ((Nat.factorial 3 : ℕ) : ℝ) / (d / 2) ^ 3 * exp (d / 2)
  let C := (35 : ℝ) ^ 3 * B
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun {D u} _ hu hs hsum {m n} hmn => ?_⟩
  let v (r : ℕ) := exp (d * (r : ℝ)) * u r
  let J := n / 16 + 1
  have hv (r : ℕ) : 0 ≤ v r := mul_nonneg (exp_nonneg _) (hu r)
  have hhead : ((box (3 * n / 4)).card : ℝ) ≤ 8 * (1 + (n : ℝ)) ^ 3 := by
    have hn : ((3 * n / 4 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
    rw [box_card, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_one,
      ← show (2 : ℝ) ^ 3 = 8 by norm_num, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    linarith only [hn]
  refine ⟨?_, ?_⟩
  · calc
      _ ≤ ∑ r ∈ range J, (8 * (1 + (n : ℝ)) ^ 3) * v r := by
        refine sum_le_sum fun r _ => mul_le_mul hhead ?_ (hu r) (by positivity)
        exact le_mul_of_one_le_left (hu r) (one_le_exp (by positivity))
      _ = (8 * (1 + (n : ℝ)) ^ 3) * ∑ r ∈ range J, v r := (mul_sum ..).symm
      _ ≤ (8 * (1 + (n : ℝ)) ^ 3) * D :=
        mul_le_mul_of_nonneg_left ((hs.sum_le_tsum _ (fun r _ => hv r)).trans hsum) (by positivity)
      _ = _ := by ring
  let K := C * exp (-(d / 32 * (n : ℝ)))
  have hpoint (j : ℕ) : ((box (m + (j + J))).card : ℝ) * u (j + J) ≤ K * v (j + J) := by
    let r := j + J
    have hn₀ : n ≤ 16 * r := by dsimp [r, J]; omega
    have hn : (n : ℝ) ≤ 16 * (r : ℝ) := by exact_mod_cast hn₀
    have hm : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    have hcard : ((box (m + r)).card : ℝ) ≤ (35 : ℝ) ^ 3 * (1 + (r : ℝ)) ^ 3 := by
      rw [box_card, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_one,
        Nat.cast_add, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 3
      linarith only [hm, hn, Nat.cast_nonneg (α := ℝ) r]
    have hpoly : (1 + (r : ℝ)) ^ 3 * exp (-(d * (r : ℝ))) ≤ B * exp (-(d / 2 * (r : ℝ))) := by
      simpa only [B, show (2 : ℝ) * (d / 2) = d by ring_nf] using
        polynomial_exp 3 (half_pos hd) (Nat.cast_nonneg (α := ℝ) r)
    have he : exp (-(d / 2 * (r : ℝ))) ≤ exp (-(d / 32 * (n : ℝ))) := by
      apply exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hn hd.le]
    have hc : ((box (m + r)).card : ℝ) * exp (-(d * (r : ℝ))) ≤ K := calc
      _ ≤ ((35 : ℝ) ^ 3 * (1 + (r : ℝ)) ^ 3) * exp (-(d * (r : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard (exp_nonneg _)
      _ = (35 : ℝ) ^ 3 * ((1 + (r : ℝ)) ^ 3 * exp (-(d * (r : ℝ)))) := mul_assoc _ _ _
      _ ≤ (35 : ℝ) ^ 3 * (B * exp (-(d / 32 * (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left (hpoly.trans (mul_le_mul_of_nonneg_left he hB.le)) (by positivity)
      _ = K := (mul_assoc _ _ _).symm
    change ((box (m + r)).card : ℝ) * u r ≤ K * v r
    calc
      _ = ((box (m + r)).card : ℝ) * ((exp (-(d * (r : ℝ))) * exp (d * (r : ℝ))) * u r) := by
        rw [← exp_add, neg_add_cancel, exp_zero, one_mul]
      _ = (((box (m + r)).card : ℝ) * exp (-(d * (r : ℝ)))) * v r := by
        simp only [v, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (hv r)
  have hs' : Summable (fun j : ℕ => v (j + J)) := (summable_nat_add_iff J).2 hs
  have htot : (∑' j : ℕ, v (j + J)) ≤ D := calc
    _ ≤ (∑ r ∈ range J, v r) + ∑' j : ℕ, v (j + J) :=
      le_add_of_nonneg_left (sum_nonneg fun r _ => hv r)
    _ = ∑' r, v r := hs.sum_add_tsum_nat_add J
    _ ≤ _ := hsum
  have htail := Summable.of_nonneg_of_le (fun j => mul_nonneg (Nat.cast_nonneg _) (hu (j + J)))
    hpoint (hs'.mul_left K)
  refine ⟨htail, (htail.tsum_le_tsum hpoint (hs'.mul_left K)).trans ?_⟩
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left htot (mul_nonneg hC.le (exp_nonneg _))).trans_eq
    (by ring)

theorem sum_card_weight {d : ℝ} (hd : 0 < d) {u : ℕ → ℝ} (hu : ∀ r, 0 ≤ u r)
    (hs : Summable (fun r : ℕ => exp (d * (r : ℝ)) * u r)) (m : ℕ) :
    Summable (fun r : ℕ => ((box (m + r)).card : ℝ) * u r) := by
  obtain ⟨C, _, h⟩ := tail_bound hd
  have hD : 0 ≤ (∑' r : ℕ, exp (d * (r : ℝ)) * u r) :=
    tsum_nonneg fun r => mul_nonneg (exp_nonneg _) (hu r)
  exact (summable_nat_add_iff (m / 16 + 1)).mp
    (h hD hu hs le_rfl (m := m) (n := m) le_rfl).2.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
