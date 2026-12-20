module

public import ONModel3D.StatisticalMechanics.LayerBridge.Marginal.Observe
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Wall

/-! Convert an alternating log partition bound to a comparison of joint and
marginal expectations, os/vector/patch.md, lines 58–67, and os/vector/bridge.md,
lines 40–48. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Marginal

open MeasureTheory LeeYang Capacity

variable {I : Type*} [Fintype I] {N : ℕ+}
  {H F G U V : (I → Spin N) → ℝ} {c : ℝ}

def weight (H F : (I → Spin N) → ℝ) : ℝ :=
  ∫ σ, F σ * Real.exp (H σ) ∂prior I N

def Comparable (H : (I → Spin N) → ℝ) (c : ℝ) (F G : (I → Spin N) → ℝ) : Prop :=
  Real.exp (-c) * (weight H F * weight H G) ≤ weight H (fun σ => F σ * G σ) * partition H ∧
    weight H (fun σ => F σ * G σ) * partition H ≤ Real.exp c * (weight H F * weight H G)

theorem weight_exp (H U : (I → Spin N) → ℝ) :
    weight H (fun σ => Real.exp (U σ)) = partition (fun σ => H σ + U σ) := by
  simp only [weight, partition, Real.exp_add, mul_comm]

theorem comparable_of_ratio (hH : Continuous H) (hU : Continuous U) (hV : Continuous V)
    (h : |ratio (fun W => Real.log (partition (fun σ => H σ + W σ))) U V| ≤ c) :
    Comparable H c (fun σ => Real.exp (U σ)) (fun σ => Real.exp (V σ)) := by
  have hu : 0 < partition (fun σ => H σ + U σ) := LeeYang.partition_pos (hH.add hU)
  have hv : 0 < partition (fun σ => H σ + V σ) := LeeYang.partition_pos (hH.add hV)
  have huv : 0 < partition (fun σ => H σ + (U σ + V σ)) :=
    LeeYang.partition_pos (hH.add (hU.add hV))
  simp only [ratio, Pi.zero_apply, add_zero, Pi.add_apply, sub_sub] at h
  obtain ⟨hl, hr⟩ := abs_le.mp h
  have hl' := Real.exp_le_exp.mpr hl
  have hr' := Real.exp_le_exp.mpr hr
  simp only [Real.exp_sub, Real.exp_add, Real.exp_log (LeeYang.partition_pos hH),
    Real.exp_log hu, Real.exp_log hv, Real.exp_log huv] at hl' hr'
  simp only [Comparable, ← Real.exp_add, weight_exp]
  rw [mul_comm _ (partition H)]
  exact ⟨(le_div_iff₀ (mul_pos hu hv)).mp hl', (div_le_iff₀ (mul_pos hu hv)).mp hr'⟩

theorem Comparable.mean (h : Comparable H c F G) (hH : Continuous H) :
    Real.exp (-c) * (LeeYang.mean H F * LeeYang.mean H G) ≤
        LeeYang.mean H (fun σ => F σ * G σ) ∧
      LeeYang.mean H (fun σ => F σ * G σ) ≤
        Real.exp c * (LeeYang.mean H F * LeeYang.mean H G) := by
  have hp := LeeYang.partition_pos hH
  have hl := (div_le_div_iff_of_pos_right (mul_pos hp hp)).mpr h.1
  have hr := (div_le_div_iff_of_pos_right (mul_pos hp hp)).mpr h.2
  simpa only [LeeYang.mean, ← mul_div_assoc (Real.exp _), div_mul_div_comm, weight,
    mul_div_mul_right _ _ hp.ne'] using And.intro hl hr

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Marginal
end
end
