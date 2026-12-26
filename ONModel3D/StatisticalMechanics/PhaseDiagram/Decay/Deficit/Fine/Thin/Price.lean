module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin.Moment

/-! The dilation coefficient absorbs the next scale whenever the desired power is strictly smaller than the cancellation order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin

open Finset MeasureTheory Cumulant
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {p a : ℤ} {x z o : Site} {q t k l d n w R s : ℕ} {β ρ b B m : ℝ}
  {Z F : SpinConfiguration N → ℝ} {H : Site → Site → ℝ} {γ : Site → ℝ}

def raise (t : ℕ) (A : ℝ) := (16:ℝ)^t + 4 * 2^t * A

variable {A : ℝ}

theorem raise_pos (ha : 0 ≤ A) (t : ℕ) : 0 < raise t A := by
  unfold raise
  positivity

theorem base (ha : 0 ≤ A) (hw : 1 ≤ w) (hs : w ≤ 16*s) :
    1 ≤ raise t A * ((s:ℝ)/w)^t := by
  have h₀ : (w:ℝ) ≤ 16*s := by exact_mod_cast hs
  have h₁ : 1 ≤ 16*((s:ℝ)/w) := by rw [← mul_div_assoc,one_le_div (by positivity)]; exact h₀
  refine (one_le_pow₀ (n := t) h₁).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem bill (ha : 0 ≤ A) (ht : t < l) :
    2 * 2^t * A + ((2:ℝ)^l)⁻¹ * 2^t * raise t A ≤ raise t A := by
  have h : ((2:ℝ)^l)⁻¹ * 2^t ≤ 1/2 := by
    rw [← div_eq_inv_mul,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) ht
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (raise_pos ha _).le)).trans ?_
  unfold raise
  linarith [show (0:ℝ) ≤ 16^t by positivity]

theorem price (ha : 0 ≤ A) (hb : 0 ≤ B) (hm : 0 ≤ m) (ht : t < l) :
    2*m * (A*B) * (((2*s:ℕ):ℝ)/w)^t +
      ((2:ℝ)^l)⁻¹ * (m * (raise t A * B) * (((2*s:ℕ):ℝ)/w)^t) ≤
        m * (raise t A*B) * ((s:ℝ)/w)^t := by
  push_cast
  rw [mul_div_assoc,mul_pow]
  have hh := mul_le_mul_of_nonneg_right (bill ha ht) (by positivity :
    0 ≤ m*B*((s:ℝ)/w)^t)
  convert hh using 1 <;> ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin
end
