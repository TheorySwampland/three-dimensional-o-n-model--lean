module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Exchange.Mean

/-! Doubling a simultaneous rotation of five planes multiplies its log gain by at least four. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Exchange

open Filter MeasureTheory LeeYang PhaseDiagram Finset
open LayerBridge.Capacity (exchange mean_add mean_sub mean_const_mul mean_neg mean_const mean_mono continuous_exchange)
open Large.Plane
open Moderate.Exchange
open Closure (q p slack power)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]
  {H ρ F G : (V → Spin N) → ℝ} {u v : E → V} {J s : E → ℝ}
  {c D ε Λ : ℝ}

variable {P : Family N (Fin 5)}

theorem ratio (hJ : ∀ e, 0 ≤ J e) (P : Family N (Fin 5)) (s : E → ℝ) :
    familyRatio P u v J (exchange u v J) (fun _ => s) =
      mean (exchange u v J) fun σ : V → Spin N => Real.exp (rise u v J P s σ) := by
  have h := familyRatio_eq (u := u) (v := v) P hJ (fun l => visible_zero (I := V) (P.ne l))
    continuous_const (fun _ => s) (P.first 0)
  rw [energy_exchange] at h
  rw [h]
  refine congrArg _ (funext fun σ => ?_)
  rw [product,rise,Real.exp_sum]
  refine prod_congr rfl fun l _ => ?_
  rw [localRatio_eq (P.ne l)]
  exact (Real.exp_log (zero_lt_one.trans_le (one_le_tableRatio hJ s _))).symm

theorem log_double (hJ : ∀ e, 0 ≤ J e) (P : Family N (Fin 5)) (s : E → ℝ) :
    4 * Real.log (familyRatio P u v J (exchange u v J) (fun _ => s)) ≤
      Real.log (familyRatio P u v J (exchange u v J) (fun _ e => 2 * s e)) := by
  have hH := continuous_exchange u v J N
  have h := compare hH (continuous_rise (u := u) (v := v) hJ P s |>.rexp) (fun _ => Real.exp_pos _)
    (continuous_const (y := (0:ℝ))) (continuous_rise (u := u) (v := v) hJ P (fun e => 2*s e) |>.rexp)
    (fun _ => Real.exp_pos _) (by norm_num : (1:ℝ) ≤ 4) (fun σ => by
      simp only [Real.log_exp,add_zero,rise,mul_sum]
      exact sum_le_sum fun l _ => tableGain_double (u := u) (v := v) hJ s _)
  rw [expect_const hH (continuous_rise (u := u) (v := v) hJ P s |>.rexp) (fun _ => Real.exp_pos _),add_zero] at h
  rw [ratio hJ,ratio hJ]
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Exchange
end
