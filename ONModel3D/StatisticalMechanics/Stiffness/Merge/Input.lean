module

public import ONModel3D.StatisticalMechanics.Stiffness.Merge.Vanish

/-! The upper bound of the rate at each fixed transverse frequency, either for
the bulk quantities or on all long prisms over all large sections, gives the
vanishing of the rate and of the stiffness, continuity/charge-sum.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Merge

open FixedCenter.Large FixedCenter.Large.Charge Filter
open scoped Topology

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

theorem pressureBound_of_bulk (h : ∀ q : ℕ, 2 ≤ q → ∀ δ : ℝ, 0 < δ → ∃ t₀ : ℝ, 0 < t₀ ∧
    ∀ t : ℝ, 0 < t → t ≤ t₀ → bulkRate β i j t ≤ bulkStiffness β i j q + δ) :
    PressureBound β i j := by
  intro Q δ hδ
  obtain ⟨t₀, h0, hb⟩ := h (max Q 2) (le_max_right _ _) δ hδ
  filter_upwards [Ioc_mem_nhdsGT h0] with t ht
  exact ⟨_, le_max_left _ _, hb t ht.1 ht.2⟩

theorem pressureBound_of_prism (hβ : 0 ≤ β) (hij : i ≠ j)
    (h : ∀ q : ℕ, 2 ≤ q → ∀ δ : ℝ, 0 < δ → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ∀ᶠ k in atTop, ∀ᶠ m in atTop,
        prismGain β i j (side m) (side k) t ≤ stiffness β i j (side m) (side k) q + δ) :
    PressureBound β i j := by
  refine pressureBound_of_bulk fun q hq δ hδ => ?_
  obtain ⟨t₀, h0, hb⟩ := h q hq δ hδ
  exact ⟨min t₀ 1, lt_min h0 one_pos, fun t ht ht1 => bulkRate_le_of_prism hβ hij ht
    (ht1.trans (min_le_right _ _)) (hb t ht (ht1.trans (min_le_left _ _)))⟩

/-- The stiffness is small at all low frequencies on all long prisms over all
large sections. -/
theorem eventually_stiffness_small (hN : 4 ≤ N.val) (hβ : 0 ≤ β) (hij : i ≠ j)
    (h : PressureBound β i j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in atTop, ∀ᶠ k in atTop, ∀ᶠ m in atTop, stiffness β i j (side m) (side k) q < ε :=
  ((tendsto_bulkStiffness hN hβ hij h).eventually (gt_mem_nhds hε)).mono fun _ hq =>
    eventually_stiffness_lt hβ hij hq

/-- The rate vanishes for small rotations and the stiffness at low frequencies
when the rate is bounded by the stiffness at each fixed frequency. -/
theorem vanish_of_prism (hN : 4 ≤ N.val) (hβ : 0 ≤ β) (hij : i ≠ j)
    (h : ∀ q : ℕ, 2 ≤ q → ∀ δ : ℝ, 0 < δ → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ∀ᶠ k in atTop, ∀ᶠ m in atTop,
        prismGain β i j (side m) (side k) t ≤ stiffness β i j (side m) (side k) q + δ) :
    Tendsto (bulkRate β i j) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (bulkStiffness β i j) atTop (𝓝 0) :=
  have hp := pressureBound_of_prism hβ hij h
  ⟨tendsto_bulkRate hN hβ hij hp, tendsto_bulkStiffness hN hβ hij hp⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Merge
end
