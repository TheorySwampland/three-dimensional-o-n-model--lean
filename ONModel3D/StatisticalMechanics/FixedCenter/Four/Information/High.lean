module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Information.Variation
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Information.Sign
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.High

/-! The high-frequency test with a fresh probe group, at an arbitrary old posterior.
See center/adaptive.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Information

open MeasureTheory PhaseDiagram Moderate.Record
open Moderate.Domination (block)

variable {N : ℕ+} {T : Type} {F : Spin N → ℝ}

def signal (F : Spin N → ℝ) (t : T) (σ : T → Spin N) : ℝ := F (σ t)

theorem continuous_signal (hF : Continuous F) (t : T) : Continuous (signal F t) :=
  hF.comp (continuous_apply t)

variable {k R : ℕ} {ν : Measure (DyadicTorus k → Spin N)} [IsProbabilityMeasure ν]
  {A : Set (Spin N → ℝ)} {C r l : ℝ}

def score (R : ℕ) (y : DyadicTorus k) (b : DyadicTorus k → Bool) : ℝ :=
  ∑ t, defect R y t * direction (b t)

theorem score_mean (hF : Continuous F) (hl : ∀ u, |l * F u| ≤ 1 / 2)
    (E : Expectation (DyadicTorus k → Spin N)) (y : DyadicTorus k) :
    ∑ b, (group (Expectation.prior ν) (continuous_signal hF)
      (fun _ _ => hl _)).mass E b * score R y b = l * E (local_difference F R y) := by
  let ν₀ := Expectation.prior ν
  let f := signal (T := DyadicTorus k) F
  have hc (t : DyadicTorus k) : Continuous (f t) := continuous_signal hF t
  have ha (t : DyadicTorus k) (x) : |l * f t x| ≤ 1 / 2 := hl _
  let B := group ν₀ hc ha
  have eq (x : DyadicTorus k → Spin N) :
      local_difference F R y x = ∑ t, defect R y t * f t x :=
    (sum_defect (fun t => F (x t)) y).symm
  have hi (t : DyadicTorus k) : Continuous fun x => defect R y t * f t x := (hc t).const_mul _
  rw [show local_difference F R y = _ from funext eq, E.sum Finset.univ hi]
  simp only [score, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  change ∑ b, B.mass E b * (defect R y t * direction (b t)) =
    l * E (fun x => defect R y t * f t x)
  simp only [mul_left_comm (B.mass E _) (defect R y t), ← Finset.mul_sum,
    E.mul _ (hc t), B, mass_direction]
  ring

theorem score_exp (hν : Regular ν A C r) (hC : 0 < C) (hF : F ∈ A)
    (hR : 0 < R) (hl : l = (8 * (R : ℝ))⁻¹) (ha : ∀ u, |l * F u| ≤ 1 / 2)
    (w : DyadicTorus k → ℝ) :
    ∑ b, (group (Expectation.prior ν) (continuous_signal (hν.continuous F hF))
      (fun _ _ => ha _)).mass (Expectation.prior ν) b * Real.exp (∑ y, w y * score R y b) ≤
      Real.exp ((C + 4) * ∑ y, w y ^ 2) := by
  let v (t : DyadicTorus k) := ∑ y, w y * defect R y t
  have he (u : DyadicTorus k → ℝ) :
      ∑ t, v t * u t = ∑ y, w y * ∑ t, defect R y t * u t := by
    simp only [v, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  have he₁ (b : DyadicTorus k → Bool) :
      ∑ y, w y * score R y b = ∑ t, v t * direction (b t) :=
    (he (fun t => direction (b t))).symm
  have he₂ (x : DyadicTorus k → Spin N) :
      ∑ t, v t * (l * signal F t x) =
        ∑ y, l * w y * (F (x y) - block R (fun t => F (x t)) y) := by
    simp only [mul_left_comm (v _) l, ← Finset.mul_sum, he (fun t => F (x t)), sum_defect,
      signal, mul_assoc]
  simp only [he₁]
  refine (mass_exp (Expectation.prior ν) (continuous_signal (hν.continuous F hF))
    (fun _ _ => ha _) v).trans ?_
  simp only [he₂]
  refine (mul_le_mul_of_nonneg_left (hν.high hC hF hR fun y => l * w y)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have h₁ : ∑ t, v t ^ 2 ≤ 4 * ∑ y, w y ^ 2 := defect_norm_le hR w
  have h₂ : (9 * (R : ℝ) ^ 2) * l ^ 2 = 9 / 64 := by
    rw [hl]
    field_simp
    norm_num
  simp only [mul_pow, ← Finset.mul_sum]
  have h₃ := mul_nonneg hC.le (Finset.sum_nonneg (s := Finset.univ) fun y _ => sq_nonneg (w y))
  rw [← mul_assoc, mul_assoc C, h₂]
  linarith

theorem high_test {κ : Type} [Fintype κ] (hν : Regular ν A C r) (hC : 0 < C)
    (hF : F ∈ A) (hR : 0 < R) (hl : l = (8 * (R : ℝ))⁻¹) (ha : ∀ u, |l * F u| ≤ 1 / 2)
    (D : Channel (DyadicTorus k → Spin N) κ) (E : Expectation (DyadicTorus k → Spin N)) :
    ∑ y, D.gain E (local_difference F R y) ≤ 256 * (C + 4) * (R : ℝ) ^ 2 *
      (D.tensor ((group (Expectation.prior ν) (continuous_signal (hν.continuous F hF))
        (fun _ _ => ha _)).rebase (Expectation.prior ν))).entropy E := by
  let B := (group (Expectation.prior ν) (continuous_signal (hν.continuous F hF))
    (fun _ _ => ha _)).rebase (Expectation.prior ν)
  have hp := D.gain_test B E (local_difference F R) (score R)
    (l := l) (by positivity : 0 < C + 4) (score_mean (ν := ν) (hν.continuous F hF) ha)
      (score_exp hν hC hF hR hl ha)
  have hs : 64 * (R : ℝ) ^ 2 * l ^ 2 = 1 := by
    rw [hl]
    field_simp
    norm_num
  have hm := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 64 * (R : ℝ) ^ 2)
  rw [← mul_assoc, hs, one_mul] at hm
  refine hm.trans_eq ?_
  change _ = 256 * (C + 4) * (R : ℝ) ^ 2 * (D.tensor B).entropy E
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Information
end
