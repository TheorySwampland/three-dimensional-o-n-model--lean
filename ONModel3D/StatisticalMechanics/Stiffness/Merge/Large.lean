module

public import ONModel3D.StatisticalMechanics.Stiffness.Merge.Input
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Result

/-! For at least twelve spin components the known bound of the rate at a
frequency which depends on the rotation is enough. The rate and the stiffness
vanish without further input when the spontaneous magnetization is zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Merge

open FixedCenter.Large FixedCenter.Large.Charge Filter
open scoped Topology

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

theorem pressureBound_of_frequency (hβ : 0 ≤ β) (hij : i ≠ j) (h : FrequencyBound β i j) :
    PressureBound β i j := by
  obtain ⟨s, hs, C, hC⟩ := h (1 / 1701) (by norm_num) (by norm_num)
  intro Q δ hδ
  have h1 : Tendsto (fun t : ℝ => C * t^s) (𝓝[>] 0) (𝓝 0) := by
    have h2 := (Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).tendsto.const_mul C
    rw [Real.zero_rpow hs.ne', mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun t : ℝ => t^(-(1 / 1701 : ℝ))) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by norm_num)
  filter_upwards [h1.eventually (gt_mem_nhds (half_pos hδ)), h3.eventually_ge_atTop (Q : ℝ),
    Ioc_mem_nhdsGT one_pos] with t ht hq h0
  refine ⟨_, Nat.cast_le.mp (hq.trans (Nat.le_ceil _)), ?_⟩
  refine bulkRate_le_of_prism hβ hij h0.1 h0.2 ?_
  filter_upwards [hC t h0.1 h0.2 (δ / 2) (half_pos hδ)] with k hk
  filter_upwards [hk] with m hm
  linarith only [hm, ht]

theorem vanish_of_large (hN : 12 ≤ N.val) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (hij : i ≠ j) :
    Tendsto (bulkRate β i j) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (bulkStiffness β i j) atTop (𝓝 0) :=
  have hp := pressureBound_of_frequency hβ.le hij (Spectrum.frequencyBound hN hβ hz hij)
  ⟨tendsto_bulkRate (by omega) hβ.le hij hp, tendsto_bulkStiffness (by omega) hβ.le hij hp⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Merge
end
