module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.FieldSource
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Finite angular means in the real probability space. The square
exponential estimate and the loss at the upper cutoff are both
independent of the number of readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Fan

open Critical Filter MeasureTheory Real
open scoped Topology

variable {Q : FieldLaw 2} {N : ℕ} {l σ : ℝ}
    {X : Lp ℝ 2 Q.toMeasure} {U : Fin N → Lp ℝ 2 Q.toMeasure}

theorem min_mem (hl : 0 ≤ l) (X : Lp ℝ 2 Q.toMeasure) :
    MemLp (fun w => min (X w) l) 2 Q.toMeasure := by
  refine (Lp.memLp X).of_le ((continuous_id.min continuous_const).comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable X)) (.of_forall fun w => ?_)
  rcases le_total (X w) l with hw|hw
  · rw [min_eq_left hw]
  rw [min_eq_right hw,norm_of_nonneg hl,norm_of_nonneg (hl.trans hw)]
  exact hw

def cap (hl : 0 ≤ l) (X : Lp ℝ 2 Q.toMeasure) : Lp ℝ 2 Q.toMeasure :=
  (min_mem hl X).toLp _

theorem cap_ae (hl : 0 ≤ l) (X : Lp ℝ 2 Q.toMeasure) :
    ⇑(cap hl X) =ᵐ[Q.toMeasure] fun w => min (X w) l := (min_mem hl X).coeFn_toLp

theorem cap_le (hl : 0 ≤ l) (hσ : 0 < σ) (hX : Tame Q.toMeasure rate σ X) :
    ‖X - cap hl X‖ ≤ 2 * exp (σ^2/(2*rate) - l) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_sub_eq]
  refine (integral_congr_ae ?_).le.trans (hX.cap_deviation rate_pos hσ l).2
  filter_upwards [cap_ae hl X] with w hw
  rw [hw]

/-- The sum of the readings weighted by the angular step. -/
def total (U : Fin N → Lp ℝ 2 Q.toMeasure) : Lp ℝ 2 Q.toMeasure :=
  (π/N) • ∑ i, U i

theorem total_ae (U : Fin N → Lp ℝ 2 Q.toMeasure) :
    ⇑(total U) =ᵐ[Q.toMeasure] fun w => (π/N) * ∑ i, U i w := by
  filter_upwards [Lp.coeFn_smul (π/N) (∑ i, U i),Lp.coeFn_fun_finsetSum Finset.univ U] with w h₁ h₂
  rw [total,h₁,Pi.smul_apply,h₂,smul_eq_mul]

theorem total_tame (hN : 0 < N) (hU : ∀ i, Tame Q.toMeasure rate σ (U i)) :
    Tame Q.toMeasure rate (π*σ) (total U) := by
  have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have he : ∑ _ : Fin N, (N:ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hn]
  have ht := Tame.average (Z := fun i => ⇑(U i)) rate_pos (fun _ _ => by positivity)
    he (fun i _ => hU i)
  refine (ht.const_mul pi_ne_zero).congr ?_
  filter_upwards [total_ae U] with w hw
  rw [hw,← Finset.mul_sum,div_eq_mul_inv,mul_assoc]

theorem total_cap_tame (hN : 0 < N) (hl : 0 ≤ l) (hU : ∀ i, Tame Q.toMeasure rate σ (U i)) :
    Tame Q.toMeasure rate (π*σ) (total fun i => cap hl (U i)) :=
  total_tame hN fun i => ((hU i).capped rate_pos hl).congr (cap_ae hl _).symm

theorem total_cap_le (hN : 0 < N) (hl : 0 ≤ l) (hσ : 0 < σ)
    (hU : ∀ i, Tame Q.toMeasure rate σ (U i)) :
    ‖total U - total (fun i => cap hl (U i))‖ ≤ 2 * π * exp (σ^2/(2*rate) - l) := by
  have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [total,total,← smul_sub,← Finset.sum_sub_distrib,norm_smul,norm_of_nonneg (by positivity : 0 ≤ π/N)]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum
    fun i _ => cap_le hl hσ (hU i))) (by positivity)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,div_mul_cancel₀ _ hn]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Fan
end
