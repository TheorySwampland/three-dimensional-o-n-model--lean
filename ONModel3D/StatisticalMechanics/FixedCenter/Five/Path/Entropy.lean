module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Path.Forward
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange.TableBound

/-! One-sided comparison with a quadratic field by the entropy of the true twist. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Path

open MeasureTheory LeeYang PhaseDiagram Finset
open Moderate.Coupling (tableSum tableSum_pos complement integral_complement)
open Moderate.Exchange (tableRatio tableGain one_le_tableRatio continuous_tableRatio)
open scoped unitInterval

variable {V E : Type} [Fintype V] [Fintype E] {d : V → ℝ} {u v : E → V} {J s : E → ℝ}
  {f g : (V → ℝ) → ℝ}

open Split Transport
variable {U W : (V → ℝ) → ℝ} {t a k L D : ℝ}

variable [DecidableEq V]

theorem plus_le (h : Box d) (hn : Network u v J D) (ht : t ≤ 1) (hs : ∀ e, |s e| ≤ t)
    (w : V → ℝ) (hw : w ∈ Set.Icc 0 d) :
    plus u v J s d w ≤ base u v J d w * Real.exp (D * t^2 * Fintype.card V) := by
  apply mul_le_mul_of_nonneg_left _ ((base_weight u v J d).pos w hw).le
  rw [← Real.log_le_iff_le_exp (zero_lt_one.trans_le (one_le_tableRatio hn.strength s w))]
  exact Moderate.Exchange.tableGain_le hn.strength hn.degree ht hs
    (fun i => (hw.2 i).trans (h.small i))

theorem Forward.compare (h : Box d) (hn : Network u v J D)
    (ht : t ≤ 1) (hs : ∀ e, |s e| ≤ t) (ha : 0 < a) (hc : Continuous U) (hu : Forward U) :
    avg d (plus u v J s d) U ≤ avg d (force u v J d a) U + D*t^2*Fintype.card V / a := by
  let b := D*t^2*Fintype.card V
  have hp := plus_weight u v hn.strength s d
  have hb := bias_weight u v J d a hc
  have hu' : Continuous (fun w => a * U w) := continuous_const.mul hc
  have h₁ := variation h hp hb (U := fun w => a * U w - b)
    (hu'.sub continuous_const).continuousOn (fun w hw => by
      apply (mul_le_mul_of_nonneg_right (plus_le h hn ht hs w hw) (Real.exp_pos _).le).trans
      rw [mul_assoc,← Real.exp_add,show D * t^2 * Fintype.card V + (a*U w-b) = a*U w by
        dsimp [b]; ring]
      exact le_rfl)
  have h₂ := variation h hb hp (U := fun w => -(a * U w))
    hu'.neg.continuousOn (fun w hw => by
      rw [bias,mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
      exact le_mul_of_one_le_right ((base_weight u v J d).pos w hw).le
        (one_le_tableRatio hn.strength s w))
  have h₃ := avg_cross h (force_weight u v J d a) hb
    (hu.cross ha.le u v hn.strength d) hc hu.mono
  rw [hp.sub (U := fun w => a * U w) (W := fun _ => b) h hu'.continuousOn continuousOn_const,
    avg_mul,hp.const h,Real.log_div (hb.mass_pos h).ne' (hp.mass_pos h).ne'] at h₁
  rw [avg_neg,avg_mul,Real.log_div (hp.mass_pos h).ne' (hb.mass_pos h).ne'] at h₂
  rw [← sub_le_iff_le_add',le_div_iff₀ ha]
  change _ ≤ b
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ ha.le]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Path
end
