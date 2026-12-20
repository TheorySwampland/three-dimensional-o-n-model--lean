module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Rare

/-! A positive threshold for the square of one continuous reading
gives a rare neighborhood, os/vector/surface.md, lines 66–88. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter
open scoped Topology

variable {N : ℕ+} {β : ℝ}

theorem rare_nhds_of_sq {F : State N β → ℝ} (hf : Continuous F)
    (hu : ∀ δ : ℝ, 0 < δ → ∀ᶠ L : ℕ in atTop, ∀ μ : State N β,
      (∑ y ∈ box L, F (moved y μ) ^ 2) ≤ δ * (L:ℝ)^2)
    {ρ : State N β} (hn : F ρ ≠ 0) : ∃ U ∈ 𝓝 ρ, Rare U := by
  have hp := sq_pos_of_ne_zero hn
  let c := F ρ ^ 2 / 2
  have hc : 0 < c := half_pos hp
  let U := {μ : State N β | c < F μ ^ 2}
  have hU : U ∈ 𝓝 ρ := (hf.pow 2).continuousAt (lt_mem_nhds (half_lt_self hp))
  refine ⟨U, hU, ?_⟩
  intro ε hε
  filter_upwards [hu (ε*c) (mul_pos hε hc)] with L hL
  intro μ
  apply (mul_le_mul_iff_left₀ hc).mp
  calc
    _ = ∑ _y ∈ visits L μ U, c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ visits L μ U, F (moved y μ) ^ 2 :=
      Finset.sum_le_sum fun _ hy => le_of_lt (mem_visits.mp hy).2
    _ ≤ ∑ y ∈ box L, F (moved y μ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun _ hy => (mem_visits.mp hy).1)
        (fun _ _ _ => sq_nonneg _)
    _ ≤ ε * c * (L:ℝ)^2 := hL μ
    _ = _ := mul_right_comm _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
