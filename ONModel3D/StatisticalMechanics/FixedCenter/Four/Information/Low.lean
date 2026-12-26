module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Information.Block
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Information.Log

/-! A weighted prediction error splits into an unweighted high-frequency cost,
a multiple of the weight, and a posterior correction with small prior mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Information

open MeasureTheory PhaseDiagram Moderate.Record

variable {Ω κ : Type} [TopologicalSpace Ω] [Fintype κ]

theorem Channel.gain_split (D : Channel Ω κ) (E : Expectation Ω) {F G U V : Ω → ℝ}
    (hG : Continuous G) (hU : Continuous U) (hV : Continuous V)
    (he : ∀ x, F x = G x + U x + V x) :
    D.gain E F ≤ 2 * D.gain E G + 4 * E (fun x => U x ^ 2) + 4 * E (fun x => V x ^ 2) := by
  have h (P : Expectation Ω) : P F ^ 2 ≤ 2 * P G ^ 2 + 4 * P U ^ 2 + 4 * P V ^ 2 := by
    have hg : Continuous fun x => G x + U x := hG.add hU
    rw [show F = _ from funext he, P.add hg hV, P.add hG hU]
    nlinarith [sq_nonneg (P G - (P U + P V)), sq_nonneg (P U - P V)]
  refine le_trans ?_ (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (D.gain_le E hU) (by norm_num : (0 : ℝ) ≤ 4)))
    (mul_le_mul_of_nonneg_left (D.gain_le E hV) (by norm_num : (0 : ℝ) ≤ 4)))
  unfold gain
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_left (h (D.lawAt E i)) (D.mass_pos E i).le).trans_eq ?_
  ring

variable {N : ℕ+} {k i : ℕ} {ν : Measure (DyadicTorus k → Spin N)} [IsProbabilityMeasure ν]
  {A : Set (Spin N → ℝ)} {C r X v w : ℝ} {F : Spin N → ℝ}

theorem gain_bound (hν : Regular ν A C r) (hF : F ∈ A)
    (D : Channel (DyadicTorus k → Spin N) κ) (E : Expectation (DyadicTorus k → Spin N))
    (x : DyadicTorus k) :
    D.gain E (centered (Expectation.prior ν) (signal F x)) ≤ 36 := by
  let M := Expectation.prior ν
  have hc := continuous_signal (hν.continuous F hF) x
  have h₁ (P : Expectation (DyadicTorus k → Spin N)) :
      |P (signal F x)| ≤ 3 := P.abs_le hc fun y => hν.bound F hF (y x)
  refine (D.gain_le E (continuous_centered M _ hc)).trans (E.le_const
    ((continuous_centered M _ hc).pow 2) fun y => ?_)
  have h₂ : |centered M (signal F x) y| ≤ 6 := by
    refine (abs_sub (signal F x y) (M (signal F x))).trans ?_
    exact (add_le_add (hν.bound F hF (y x)) (h₁ M)).trans (by norm_num)
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₃
  norm_num at h₃
  exact h₃

theorem split_weighted (hν : Regular ν A C r) (hC : 0 < C) (hF : F ∈ A)
    (hv : 0 < v) (hX : 0 < X) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (D : Channel (DyadicTorus k → Spin N) κ) (E : Expectation (DyadicTorus k → Spin N))
    (x : DyadicTorus k) (i : ℕ) :
    w * D.gain E (centered (Expectation.prior ν) (signal F x)) ≤
      2 * D.gain E (local_difference F (2 ^ i) x) + 16 * X * Real.log v ^ 2 * w +
        E (correction (Expectation.prior ν) v X F i x) := by
  let M := Expectation.prior ν
  have hc := hν.continuous F hF
  have hU := fluctuation_continuous hc i x
  have hV := continuous_centered M _ (spatial_continuous hc)
  have high := D.gain_split E (continuous_difference hc _ x) hU hV (decompose hν hC hF i x)
  have hwG := mul_le_of_le_one_left (D.gain_nonneg E (local_difference F (2 ^ i) x)) hw1
  have hwV := mul_le_of_le_one_left
    (E.const_le (F := fun σ => centered M (spatial F) σ ^ 2) (hV.pow 2) fun _ => sq_nonneg _) hw1
  have low := weighted_expectation E hv hX hw hw1 hU
  rw [correction_eq _ _ _ _ hc]
  dsimp [M] at high hwV
  linarith [mul_le_mul_of_nonneg_left high hw]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Information
end
