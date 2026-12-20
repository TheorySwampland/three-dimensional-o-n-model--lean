module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Pressure
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tuple

/-! A polynomially decaying positive insertion controls general joint tests.
The reference source need not itself be a Schwartz function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint tileIndex)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

def decay (x : Point 2) : ℝ := (Real.sqrt (1 + ∑ j, x j ^ 2) ^ 4)⁻¹

theorem decay_nonneg (x : Point 2) : 0 ≤ decay x := by unfold decay; positivity

theorem decay_le (x : Point 2) : decay x ≤ (1 + ‖x‖)⁻¹ ^ 4 * 2^4 := by
  let r := Real.sqrt (1 + ∑ j, x j ^ 2)
  have hpos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have h1 : 1 ≤ r := Real.le_sqrt_of_sq_le (by simp; positivity)
  have h2 : ‖x‖ ≤ r := by
    apply (pi_norm_le_iff_of_nonneg hpos.le).mpr
    intro i
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs, sq_abs]
    exact (Finset.single_le_sum (f := fun j => (x j)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  change (r^4)⁻¹ ≤ _
  rw [inv_pow, le_inv_mul_iff₀ (by positivity), ← div_eq_mul_inv, div_le_iff₀ (pow_pos hpos _),
    ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

def decayCoeff (ν : ProbabilityMeasure (SpinConfiguration N)) (a : Spacing) (x : Site) : ℝ :=
  amplitude ν (meshRadius a) * decay (latticePoint a.val x)

theorem decayCoeff_nonneg (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (a : Spacing) (x : Site) :
    0 ≤ decayCoeff ν a x :=
  mul_nonneg (amplitude_pos hg (meshRadius_pos a)).le (decay_nonneg _)

theorem spinForm_decay_le (ht : IsTranslationInvariant ν) (hg : ∀ x, 0 ≤ spinTwoPoint ν x)
    (a : Spacing) (S : Finset Site) :
    spinForm ν S (decayCoeff ν a) ≤ envelopeConstant^2 := by
  have hs := summable_blockWeight.mul_right ((2 : ℝ)^4)
  rw [envelopeConstant, ← summable_blockWeight.tsum_mul_right]
  apply spinForm_le ht hg (meshRadius_pos a) S _ _ hs
    (fun k => mul_nonneg (blockWeight_pos k).le (by positivity))
  intro x _
  rw [abs_of_nonneg (decayCoeff_nonneg hg a x)]
  exact mul_le_mul_of_nonneg_left
    ((decay_le _).trans (mul_le_mul_of_nonneg_right (blockWeight_bound a x) (by positivity)))
    (amplitude_pos hg (meshRadius_pos a)).le

/-- A common Laplace estimate for both signs of a finitely supported
positive reference source. -/
theorem HasComponentPressure.exp_decay_le (hp : HasComponentPressure ν)
    (ht : IsTranslationInvariant ν) (hg : ∀ x, 0 ≤ spinTwoPoint ν x)
    (a : Spacing) (S : Finset Site) (i : Fin N) (t : ℝ) (ht1 : |t| = 1) :
    (∫ σ, Real.exp (t * weightedSpin S (decayCoeff ν a) σ i) ∂ν.toMeasure) ≤
      Real.exp (envelopeConstant^2) := by
  have he (x : Site) : |t * decayCoeff ν a x| = decayCoeff ν a x := by
    rw [abs_mul, ht1, one_mul, abs_of_nonneg (decayCoeff_nonneg hg a x)]
  have hb := hp i S (fun x => t * decayCoeff ν a x)
  simp only [he, mul_assoc, ← Finset.mul_sum] at hb
  simp only [weightedSpin_apply]
  refine hb.trans (Real.exp_le_exp.mpr ?_)
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast N.pos
  exact (div_le_div_of_nonneg_right (spinForm_decay_le ht hg a S) (by positivity)).trans
    (div_le_self (sq_nonneg _) (by linarith))

theorem HasComponentPressure.exp_abs_decay_le (hp : HasComponentPressure ν)
    (ht : IsTranslationInvariant ν) (hg : ∀ x, 0 ≤ spinTwoPoint ν x)
    (a : Spacing) (S : Finset Site) (i : Fin N) :
    (∫ σ, Real.exp |weightedSpin S (decayCoeff ν a) σ i| ∂ν.toMeasure) ≤
      2 * Real.exp (envelopeConstant^2) := by
  let X (σ : SpinConfiguration N) := weightedSpin S (decayCoeff ν a) σ i
  have hc : Continuous X := continuous_weightedSpin_apply N S _ i
  have hi : Integrable (fun σ => Real.exp (X σ)) ν.toMeasure :=
    hc.rexp.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hn : Integrable (fun σ => Real.exp (-X σ)) ν.toMeasure :=
    hc.neg.rexp.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_mono (hc.abs.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hi.add hn) (fun σ => Real.exp_abs_le (X σ))).trans ?_
  simp only [Pi.add_apply, integral_add hi hn, two_mul]
  exact add_le_add (by simpa only [one_mul, X] using hp.exp_decay_le ht hg a S i 1 abs_one)
    (by simpa only [neg_one_mul, X] using hp.exp_decay_le ht hg a S i (-1) (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
