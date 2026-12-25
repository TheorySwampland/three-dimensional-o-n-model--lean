module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange.Pointwise

/-! Means of finite sums, and the ratio of the partition functions for one plane
and for six planes as means of the conditional increases,
research/critical-state/work/moderate.md, section 7.3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open Large.Plane
open LayerBridge.Capacity (mean_add mean_const)
open scoped ComplexConjugate

variable {N : ℕ+}

theorem mean_sum {I L : Type} [Fintype I] {H : (I → Spin N) → ℝ} (hH : Continuous H)
    (S : Finset L) {F : L → (I → Spin N) → ℝ} (hF : ∀ l, Continuous (F l)) :
    mean H (fun σ => ∑ l ∈ S, F l σ) = ∑ l ∈ S, mean H (F l) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mean_const hH]
  | @insert l S hl ih =>
    simp only [Finset.sum_insert hl]
    rw [mean_add H (hF l) (continuous_finsetSum _ fun l _ => hF l) hH, ih]

theorem familyRatio_rise {I E : Type} [Fintype I] [Fintype E] {u v : E → I} {J : E → ℝ}
    (hJ : ∀ e, 0 ≤ J e) (P : Family N (Fin 6)) (s : E → ℝ) :
    familyRatio P u v J (exchange u v J) (fun _ => s) =
      mean (exchange u v J) fun σ : I → Spin N => Real.exp (rise u v J P s σ) := by
  have h := familyRatio_eq (u := u) (v := v) P hJ (fun l => visible_zero (I := I) (P.ne l))
    continuous_const (fun _ => s) (P.first 0)
  rw [energy_exchange] at h
  rw [h]
  refine congrArg _ (funext fun σ => ?_)
  rw [product, rise, Real.exp_sum]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [localRatio_eq (P.ne l)]
  exact (Real.exp_log (zero_lt_one.trans_le (one_le_tableRatio hJ s _))).symm

theorem gain_eq {I E : Type} [Fintype I] [Fintype E] {u v : E → I} {J : E → ℝ} {a b : Fin N}
    (hab : a ≠ b) (hJ : ∀ e, 0 ≤ J e) (s : E → ℝ) :
    Large.gain u v J a b (exchange u v J) s =
      Real.log (mean (exchange u v J) (localRatio (N := N) (I := I) a b u v J 0 s)) := by
  have h := ratio_eq_mean (u := u) (v := v) hab hJ (visible_zero (I := I) hab)
    continuous_const s
  rw [energy_exchange] at h
  rw [Large.gain, h]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange
end
