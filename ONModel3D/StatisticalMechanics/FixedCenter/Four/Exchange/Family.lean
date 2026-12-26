module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Exchange.Mean

/-! Doubling a simultaneous tilt for any finite family of orthogonal planes.
This is the family version of the five-plane doubling bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Exchange

open LeeYang PhaseDiagram Finset
open LayerBridge.Capacity (exchange continuous_exchange)
open Large.Plane
open Moderate.Exchange
open Five.Exchange (expect_const)

variable {N : ℕ+} {V E L : Type} [Fintype V] [Fintype E] [Fintype L]
  {u v : E → V} {J : E → ℝ}

theorem ratio (hJ : ∀ e, 0 ≤ J e) (P : Family N L) (s : E → ℝ) :
    familyRatio P u v J (exchange u v J) (fun _ => s) =
      mean (exchange u v J) fun σ : V → Spin N => Real.exp (rise u v J P s σ) := by
  have h := familyRatio_eq (u := u) (v := v) P hJ (fun l => visible_zero (I := V) (P.ne l))
    continuous_const (fun _ => s) ⟨0, N.pos⟩
  rw [energy_exchange] at h
  refine h.trans (congrArg _ (funext fun σ => ?_))
  rw [product, rise, Real.exp_sum]
  refine prod_congr rfl fun l _ => ?_
  rw [localRatio_eq (P.ne l)]
  exact (Real.exp_log (zero_lt_one.trans_le (one_le_tableRatio hJ s _))).symm

theorem log_double (hJ : ∀ e, 0 ≤ J e) (P : Family N L) (s : E → ℝ) :
    4 * Real.log (familyRatio P u v J (exchange u v J) (fun _ => s)) ≤
      Real.log (familyRatio P u v J (exchange u v J) (fun _ e => 2 * s e)) := by
  have hH := continuous_exchange u v J N
  have h₁ := (continuous_rise (u := u) (v := v) hJ P s).rexp
  have h₂ := (continuous_rise (u := u) (v := v) hJ P (fun e => 2*s e)).rexp
  have h := Five.Exchange.compare hH h₁ (fun _ => Real.exp_pos _)
    (continuous_const (y := (0:ℝ))) h₂ (fun _ => Real.exp_pos _) (by norm_num : (1:ℝ) ≤ 4)
    fun σ => by
      simp only [Real.log_exp, add_zero, rise, mul_sum]
      exact sum_le_sum fun l _ => tableGain_double (u := u) (v := v) hJ s _
  rw [expect_const hH h₁ (fun _ => Real.exp_pos _), add_zero] at h
  rw [ratio hJ, ratio hJ]
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Exchange
end
