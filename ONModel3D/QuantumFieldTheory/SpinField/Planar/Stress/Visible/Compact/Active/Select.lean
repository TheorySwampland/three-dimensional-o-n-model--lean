module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Coordinate

/-!
# Two-scale selection with countably many checks

At stage j retain one varying exterior derivative, the first j
fixed reflection probes and the j-th shell estimate. The width is
chosen before the grid.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Active

open Critical Filter QFTInfra.Foundation Metric
open Construction Construction.Difference
open scoped Topology ContDiff


theorem select (P : ℕ → ℕ → ℕ → Prop)
    (g : ℕ → ℕ → ℝ) (d : ℕ → ℝ) (s : ℕ → ℕ → ℕ → ℝ) (q : ℕ → ℝ)
    (hp : ∀ i, ∀ᶠ k in atTop, ∀ᶠ r in atTop, P i k r)
    (hg : ∀ᶠ k in atTop, Tendsto (g k) atTop (𝓝 (d k)))
    (hs : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ r in atTop, dist (s i k r) (q i) < ε) :
    ∃ ψ φ : ℕ → ℕ, Tendsto ψ atTop atTop ∧ Tendsto φ atTop atTop ∧
      (∀ j, P j (ψ j) (φ j)) ∧
      Tendsto (fun j => g (ψ j) (φ j) - d (ψ j)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun j => s i (ψ j) (φ j)) atTop (𝓝 (q i)) := by
  let e := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hall (j : ℕ) : ∃ k r : ℕ, j ≤ k ∧ j ≤ r ∧ P j k r ∧ dist (g k r) (d k) < e j ∧
      ∀ i ≤ j, dist (s i k r) (q i) < e j := by
    have hε : 0 < e j := by unfold e; positivity
    have hh := (eventually_all_finite (Set.finite_Iic j)).mpr
      (fun i _ => hs i (e j) hε)
    obtain ⟨k, hk, hR, hD, hS⟩ :=
      ((eventually_ge_atTop j).and ((hp j).and (hg.and hh))).exists
    obtain ⟨r, hr, hP, hG, hQ⟩ := ((eventually_ge_atTop j).and
      (hR.and ((Metric.tendsto_nhds.mp hD _ hε).and
        ((eventually_all_finite (Set.finite_Iic j)).mpr hS)))).exists
    exact ⟨k, r, hk, hr, hP, hG, hQ⟩
  choose ψ φ hψ hφ hP hg' hs' using hall
  refine ⟨ψ, φ, tendsto_atTop_mono hψ tendsto_id, tendsto_atTop_mono hφ tendsto_id,
    hP, ?_, ?_⟩
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [he.eventually_lt_const hε] with j hj
    rw [Real.dist_eq, sub_zero, ← Real.dist_eq]
    exact (hg' j).trans hj
  intro i
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [he.eventually_lt_const hε, eventually_ge_atTop i] with j hj hi
  exact (hs' j i hi).trans hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Active
end
