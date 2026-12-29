module

public import UniqueCFT.Entropy.SweepCell
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Extend the orientations sampled by a sequence to all scales while
preserving every sampled displacement and orientation. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer

open Filter Set UniqueCFT.Entropy
open scoped Topology

theorem extend_pose {ω : ℕ → Circle × ℂ} {θ : Circle}
    (hω : ∀ i, (ω i).2 ∈ Sweep.cell) (s : ℕ → ℕ)
    (hθ : Tendsto (fun j => (ω (s j)).1) atTop (𝓝 θ)) :
    ∃ v : ℕ → Circle × ℂ, (∀ i, (v i).2 ∈ Sweep.cell) ∧
      Tendsto (fun i => (v i).1) atTop (𝓝 θ) ∧ ∀ j, v (s j) = ω (s j) := by
  classical
  let v (i : ℕ) := if i ∈ range s then ω i else (θ,(ω i).2)
  refine ⟨v,fun i => ?_,tendsto_def.mpr fun W hW => ?_,fun j => ?_⟩
  · by_cases hi : i ∈ range s <;> simpa only [v,hi,ite_true,ite_false] using hω i
  · obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_def.mp hθ W hW)
    filter_upwards [eventually_gt_atTop ((Finset.range N).sup s)] with i hi
    by_cases hr : i ∈ range s
    · obtain ⟨j,rfl⟩ := hr
      have hj : N ≤ j := le_of_not_gt fun h =>
        (not_le_of_gt hi) (Finset.le_sup (f := s) (Finset.mem_range.mpr h))
      simpa only [mem_preimage,v,mem_range_self,ite_true] using hN j hj
    · simpa only [mem_preimage,v,hr,ite_false] using mem_of_mem_nhds hW
  · simp only [v,mem_range_self,ite_true]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
end
