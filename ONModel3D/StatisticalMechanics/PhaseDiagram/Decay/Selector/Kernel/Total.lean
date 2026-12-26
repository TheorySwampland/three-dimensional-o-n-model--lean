module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Capacity.Volume

/-! Total area of the tapered windows of the cells away from the ends, before
or after reflection. Both losses, at the ends and at the walls, vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Kernel

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open Capacity
open scoped Classical ENNReal Topology

variable {k g₀ D : ℕ} {U : Finset Cell}

/-- The volume missing at the ends. -/
theorem size_limit (k g₀ : ℕ) (U : Finset Cell) :
    Tendsto (fun t : Run => size t.g (t.cells k g₀ U)) refineLimit (𝓝 (size g₀ U)) := by
  have h1 := tendsto_const_nhds (x := size g₀ U) |>.sub (tendsto_shallow k g₀ U)
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [tendsto_mesh.eventually (eventually_ge_atTop g₀)] with t ht
  rw [← size_refine ht U, size, size, size, ← sub_mul, card_sdiff_of_subset (t.cells_sub _ _ _),
    Nat.cast_sub (card_le_card (t.cells_sub _ _ _)), sub_sub_cancel]

theorem bulk_limit (k g₀ : ℕ) (U : Finset Cell) (σ : Cell → Cell) :
    Tendsto (fun t : Run => ∑ z ∈ t.cells k g₀ U, bulk t.g (σ z)) refineLimit
      (𝓝 (size g₀ U)) := by
  have h1 : Tendsto (fun t : Run => 1 - 12 / (2 : ℝ) ^ (t.g + 3)) refineLimit (𝓝 1) := by
    have h2 := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_atTop_mono (f := Run.g) (fun t => Nat.le_add_right t.g 3) tendsto_mesh)
    simpa only [sub_zero, Function.comp_apply] using (tendsto_const_nhds (x := (1 : ℝ))).sub (h2.const_div_atTop 12)
  have h3 := (size_limit k g₀ U).mul h1
  rw [mul_one] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h3 (size_limit k g₀ U) (fun t => ?_) (fun t => ?_)
  · dsimp only
    exact le_trans (le_of_eq (by rw [sum_const, nsmul_eq_mul, size, mul_assoc]))
      (sum_le_sum fun z _ => (bulk_bounds t.g (σ z)).1)
  · exact (sum_le_sum fun z _ => (bulk_bounds t.g (σ z)).2).trans_eq
      (by rw [sum_const, nsmul_eq_mul]; rfl)

theorem fill_limit (hu : U ⊆ cube D g₀) (k : ℕ) :
    ∀ᶠ t in refineLimit,
      Tendsto (fun R => ∑ z ∈ t.cells k g₀ U, fill D t.g z R) atTop
        (𝓝 (∑ z ∈ t.cells k g₀ U, bulk t.g z)) ∧
      Tendsto (fun R => ∑ z ∈ t.cells k g₀ U, fill D t.g (mirror z) R) atTop
        (𝓝 (∑ z ∈ t.cells k g₀ U, bulk t.g (mirror z))) := by
  filter_upwards [tendsto_mesh.eventually (eventually_ge_atTop g₀)] with t ht
  have h1 (z) (hz : z ∈ t.cells k g₀ U) : z ∈ cube D t.g := by
    obtain ⟨p, hp, h⟩ := mem_biUnion.mp (t.cells_sub _ _ _ hz)
    exact parts_cube ht (hu hp) h
  exact ⟨tendsto_finsetSum _ fun z hz => tendsto_fill (h1 z hz),
    tendsto_finsetSum _ fun z hz => tendsto_fill (mirror_cube (h1 z hz))⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Kernel
end
