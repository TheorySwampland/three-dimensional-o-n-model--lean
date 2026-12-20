module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Even
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tuple

/-! Fourth moments for a small block, in the full susceptibility
normalization. The row sum uses the original scale even if the
support is much smaller. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n : ℕ} {S : Finset Site} {c : Site → ℝ} {B : ℝ}

theorem spinForm_constant_le (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (hn : 0 < n)
    (hd : ∀ x ∈ S, ∀ y ∈ S, y - x ∈ box n) :
    spinForm ν S (fun _ => amplitude ν n) ≤ S.card / (n:ℝ)^3 := by
  have hpos : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have ht : amplitude ν n ^ 2 * susceptibility ν n = ((n:ℝ)^3)⁻¹ := by
    rw [← one_div,eq_div_iff (by positivity : (n:ℝ)^3 ≠ 0),mul_assoc,
      mul_comm (susceptibility ν n),amplitude_sq_mul hg hn]
  rw [spinForm,div_eq_mul_inv,← ht,← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro x hx
  rw [← Finset.mul_sum,← sq]
  exact mul_le_mul_of_nonneg_left (sum_spinTwoPoint_le hg (hd x hx)) (sq_nonneg _)

theorem spinForm_filter (ν : ProbabilityMeasure (SpinConfiguration N)) (S : Finset Site)
    (c : Site → ℝ) (P : Site → Prop) [DecidablePred P] :
    spinForm ν S (fun x => if P x then c x else 0) = spinForm ν (S.filter P) c := by
  unfold spinForm
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : P x <;> simp [hx,Finset.sum_filter,ite_mul,mul_ite]

def fourthConstant : ℝ := 2 * (4 * Real.exp 1 * 2)^2

theorem fourthConstant_pos : 0 < fourthConstant := by unfold fourthConstant; positivity

theorem HasComponentPressure.exp_weight_le (he : HasComponentPressure ν)
    (hc : ∀ x, 0 ≤ c x) (hB : 0 ≤ B) (hb : spinForm ν S c ≤ B) (i : Fin N) (t : ℝ) :
    (∫ σ, Real.exp (t * weightedSpin S c σ i) ∂ν.toMeasure) ≤ Real.exp (t^2 * B) := by
  have h := he i S (fun x => t * c x)
  simp only [weightedSpin_apply,Finset.mul_sum,← mul_assoc]
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have heq : spinForm ν S (fun x => |t * c x|) = t^2 * spinForm ν S c := by
    simp only [spinForm,Finset.mul_sum,abs_mul,abs_of_nonneg (hc _)]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← sq_abs t]
    ring
  rw [heq]
  have hN : (1:ℝ) ≤ N := by exact_mod_cast N.pos
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
    (by positivity : 0 ≤ 2 * (N:ℝ))).trans
      (div_le_self (mul_nonneg (sq_nonneg _) hB) (by linarith))

theorem HasComponentPressure.fourth_le (he : HasComponentPressure ν)
    (ht : IsTranslationInvariant ν) (hs : IsSpinSymmetric ν)
    (hc : ∀ x, 0 ≤ c x) (hB : 0 ≤ B) (hb : spinForm ν S c ≤ B) (i : Fin N) :
    (∫ σ, weightedSpin S c σ i ^ 4 ∂ν.toMeasure) ≤ fourthConstant * B^2 := by
  have h2 : (∫ σ, weightedSpin S c σ i ^ 2 ∂ν.toMeasure) ≤ Real.sqrt B ^ 2 := by
    rw [hs.integral_weightedSpin_sq ht,Real.sq_sqrt hB]
    exact (div_le_div_of_nonneg_right hb (by positivity)).trans
      (div_le_self hB (by exact_mod_cast N.pos))
  have hx (t : ℝ) : (∫ σ, Real.exp (t * weightedSpin S c σ i) ∂ν.toMeasure) ≤
      Real.exp ((t * Real.sqrt B)^2) := by
    rw [mul_pow,Real.sq_sqrt hB]
    exact he.exp_weight_le hc hB hb i t
  have h := even_integral_le_of_exp ν (continuous_weightedSpin_apply _ _ _ i)
    (Real.sqrt_nonneg B) h2 hx 2
  rw [pow_mul (Real.sqrt B),Real.sq_sqrt hB] at h
  simpa only [Nat.cast_ofNat,fourthConstant] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
