module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Young

/-! The reduction to disorder/average.md (2) for the circle system. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open LeeYang (mean)
open LayerBridge.Capacity (mean_mono mean_const_mul)
open FixedCenter.Large.Lift (exists_ramp)

/-- Once the XY estimate is established, the radius law can be integrated out at
the current field strength. No comparison between two radius laws is used. -/
theorem of_planar (N : ℕ+) (D : ℝ)
    (h : ∃ C : ℝ, 0 < C ∧ Planar (6 * |D| + 1) C) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
      (A : Frame N V E D) (f : V → ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      A.delta f ≤ C * ∑ x, (A.m f x) ^ (16 / 5 : ℝ) := by
  obtain ⟨p, hp, hr⟩ := exists_ramp N
  obtain ⟨C, hC, hc⟩ := h
  let a := p / Real.exp (2 * |6 * D| + 4)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨C * 24 / a, by positivity, ?_⟩
  intro V E _ _ _ A f hf
  obtain ⟨t, ht, hpay⟩ := mean_price A hf (hr A.i A.j A.ij)
  have h1 := mean_mono (Probe.continuous_action A f) (continuous_loss A hf)
    ((continuous_price A hf t).const_mul C)
    (fun σ => hc (conditional A hf σ) (conditional_limited A hf σ) t ht)
  rw [mean_const_mul] at h1
  refine (variance A hf).trans (h1.trans ?_)
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hpay hC.le).trans_eq ?_)
  · change _ * a = C * (a * _)
    ring
  · ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
