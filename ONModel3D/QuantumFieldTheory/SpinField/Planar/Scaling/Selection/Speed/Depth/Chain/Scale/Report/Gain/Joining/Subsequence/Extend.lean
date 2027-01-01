module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Visit

/-! A sequence converging on the image of a visit may be
completed by zero elsewhere. Initial repetitions of indices give
only finitely many exceptions. No injectivity is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Subsequence

open Filter
open scoped Topology Classical

variable {σ : ℕ → ℕ}

theorem on_image {P : ℕ → Prop} (h : ∀ᶠ n in map σ atTop, P n) :
    ∀ᶠ n in atTop, n ∈ Set.range σ → P n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_map.mp h)
  filter_upwards [eventually_gt_atTop ((Finset.range N).sup σ)] with n hn
  rintro ⟨i,rfl⟩
  apply hN
  exact le_of_not_gt fun hi =>
    hn.not_ge (Finset.le_sup (f := σ) (Finset.mem_range.mpr hi))

theorem extend {X H : Type*} [TopologicalSpace X] [Zero X] [Zero H]
    {v : X → H} (h₀ : v 0 = 0) {x : ℕ → X}
    (hx : Tendsto x (map σ atTop) (𝓝 0))
    (hv : ∀ᶠ n in map σ atTop, v (x n) = 0) :
    ∃ y : ℕ → X, Tendsto y atTop (𝓝 0) ∧ (∀ᶠ n in atTop, v (y n) = 0) ∧
      y =ᶠ[map σ atTop] x := by
  let y (n : ℕ) := if n ∈ Set.range σ then x n else 0
  refine ⟨y,?_,?_,?_⟩
  · refine tendsto_def.mpr fun U hU => ?_
    have h : ∀ᶠ n in map σ atTop, x n ∈ U := hx hU
    filter_upwards [on_image h] with n hn
    change y n ∈ U
    unfold y
    split
    · exact hn ‹_›
    · exact mem_of_mem_nhds hU
  · filter_upwards [on_image hv] with n hn
    unfold y
    split
    · exact hn ‹_›
    · exact h₀
  · exact eventually_map.mpr (.of_forall fun n => ite_eq_left (Set.mem_range_self n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Subsequence
end
