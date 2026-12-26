module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Failure
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price.Sum

/-! Reserve a small part of the integrability of the position price to pay for
failed separations. All rank estimates use the actual, possibly displaced, tuple. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset Cumulant.Count

variable {ι : Type} {L θ θ' : ℝ} {D : Finset ι} {d : ι → ℕ}

theorem rate_rpow (hL : 0 < L) (hd : ∀ i ∈ D, 1 ≤ d i) :
    rate D L d θ ^ θ' = rate D L d (θ*θ') := by
  have hp (i : ι) (hi : i ∈ D) : 0 < L/d i := by have := hd i hi; positivity
  apply Real.log_injOn_pos (Real.rpow_pos_of_pos (rate_pos hL hd) _) (rate_pos hL hd)
  rw [Real.log_rpow (rate_pos hL hd),log_rate hp,log_rate hp]
  ring

theorem rate_le_one (hd : ∀ i ∈ D, 1 ≤ L/d i) (ht : 0 ≤ θ) : rate D L d θ ≤ 1 := by
  refine (rate_anti hd ht).trans_eq ?_
  simp [rate]

/-- A scalar form of the interpolation, with no restriction on the sign of `E`. -/
theorem price_split {v E : ℝ} (hv : 0 < v) (hv' : v ≤ 1) :
    Real.exp ((1-1/10^4)*E) ≤
      v^(1/20000:ℝ) * (Real.exp ((1-1/20000)*E) + v⁻¹) := by
  have h := Real.log_nonpos hv.le hv'
  have he : v⁻¹ = Real.exp (-Real.log v) := by rw [Real.exp_neg,Real.exp_log hv]
  rw [Real.rpow_def_of_pos hv,he,mul_add,← Real.exp_add,← Real.exp_add]
  rcases le_total (-Real.log v) E with hE|hE
  · refine le_add_of_le_of_nonneg ?_ (Real.exp_pos _).le
    exact Real.exp_le_exp.mpr (by linarith)
  refine le_add_of_nonneg_of_le (Real.exp_pos _).le ?_
  exact Real.exp_le_exp.mpr (by linarith)

variable {β : Type} {X : Finset β}

/-- Trade an upper bound for the count for a gain in the sum of the squares. -/
theorem price_trade {A B : ℝ} {E : β → ℝ} (hL : 0 < L)
    (hd : ∀ i ∈ D, 1 ≤ d i ∧ 1 ≤ L/d i)
    (hX : (#X:ℝ) ≤ A * rate D L d (1/800))
    (hs : ∑ x ∈ X, Real.exp ((1-1/20000)*E x) ≤ B) :
    ∑ x ∈ X, Real.exp ((1-1/10^4)*E x) ≤
      (B+A) * rate D L d (1/16000000) := by
  have h₁ (i : ι) (hi : i ∈ D) := (hd i hi).1
  have hv := rate_pos (θ := 1/800) hL h₁
  have hv' := rate_le_one (θ := 1/800) (fun i hi => (hd i hi).2) (by norm_num)
  refine (sum_le_sum (fun x (_ : x ∈ X) => price_split (E := E x) hv hv')).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, rate_rpow hL h₁,
    show (1/800:ℝ) * (1/20000) = 1/16000000 by norm_num,mul_comm]
  exact mul_le_mul_of_nonneg_right (add_le_add hs (by rwa [← div_eq_mul_inv,div_le_iff₀ hv]))
    (rate_nonneg hL.le)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
