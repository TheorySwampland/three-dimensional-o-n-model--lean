module

public import ONModel3D.StatisticalMechanics.Cylinder.Count.Moment

/-! One common compact interval and one common mass bound suffice, even when the internal type and the momentum vary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count

open Set Filter

variable {N d L : ℕ+} {β ρ c lead : ℝ} {R : Action N d} {p : Option Momentum}
variable {u v A M ε : ℝ}

theorem control (hv : IsVacuumValue N L β lead) (hA : shift ρ c L ≤ A)
    (hbound : (∑' i, (model R p).weight i) ≤ M)
    (h : TraceEstimate β ρ lead c L R p 1 ε)
    (h₀ : |(actual β ρ lead c L R p).moment 0 - (model R p).moment 0| ≤ 1) :
    (actual β ρ lead c L R p).Control (Real.exp (max 0 A)) (|M| + 1) ∧
      (model R p).Control (Real.exp (max 0 A)) (|M| + 1) := by
  obtain ⟨hs,ht⟩ := finite_weight h
  have hb := hbound.trans (le_abs_self M)
  rw [Series.moment_zero, Series.moment_zero] at h₀
  refine ⟨⟨actual_point hv hA, hs, ?_⟩,
    ⟨fun i _ => model_point R p A i, ht, hb.trans (le_add_of_nonneg_right zero_le_one)⟩⟩
  linarith only [hb, (abs_le.mp h₀).2]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count
end
