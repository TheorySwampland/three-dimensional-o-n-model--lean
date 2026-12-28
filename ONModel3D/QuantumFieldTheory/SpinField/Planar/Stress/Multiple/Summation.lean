module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation.Joint

/-! # Multi-parameter elimination and joint convergence of positive widths -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation

open Filter
open scoped Topology

/-- A mixed difference bound with one neutral factor in each coordinate
and any finite collection of contracting factors gives one joint limit.
Only existence is needed for the limits with other widths held fixed. -/
theorem joint_limit {ι X E : Type*} [DecidableEq ι] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a : ℝ} {F : (ι → ℝ) → X → E} {l : List (ι × ℝ)}
    (ha : 0 < a) (b : List (ι × ℝ)) (axes : List ι)
    (hp : l.Perm (b ++ axes.map (fun i => (i,(1:ℝ)))))
    (hb : ∀ z ∈ b, 0 ≤ z.2 ∧ z.2 < 1) (hd : axes.Nodup) (hall : ∀ i, i ∈ axes)
    (h : Dominated (applyList l
      (fun n (p : (ι → UnitBand a) × X) => F (widths n p.1) p.2)))
    (hs : ∀ (i : ι) (w : ι → ℝ), (∀ j, 0 < w j ∧ w j ≤ 2*a) → ∀ x, ∃ v : E,
      Tendsto (fun t => F (Function.update w i t) x) (𝓝[>] 0) (𝓝 v)) :
    ∃ g : X → E, TendstoUniformly F g (𝓝[Set.pi Set.univ (fun _ : ι => Set.Ioi (0:ℝ))] 0) := by
  obtain ⟨_,hu⟩ := uniform_limit_of_perm b axes hp hb hd hall h
  exact uniform_of_single ha hu hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation
end
