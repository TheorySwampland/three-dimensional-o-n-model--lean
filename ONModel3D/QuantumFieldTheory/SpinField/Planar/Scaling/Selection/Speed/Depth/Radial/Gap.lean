module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Cut.Filter
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Tactic.Linarith

/-! A finite heat band isolates the physical energy four. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial

open Set Threshold Threshold.Transport Module.End
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gap (T : E →L[ℝ] E) [FiniteDimensional ℝ (band T 5)] :
    ∃ η ∈ Set.Ioc (0 : ℝ) 1, ∀ d : ℝ, |4 - d| ≤ η →
      ∀ v ∈ level T d, v ≠ 0 → d = 4 := by
  let A : Module.End ℝ (band T 5) := T.toLinearMap.restrict (Cut.band_invariant T 5)
  let D : Set ℝ := {d | A.HasEigenvalue (Real.exp (-d))}
  have hD : D.Finite :=
    A.finite_hasEigenvalue.preimage (Real.exp_injective.comp neg_injective).injOn
  let S : Set ℝ := D \ {4}
  have hS : IsClosed S := (hD.subset Set.sdiff_subset).isClosed
  have h4 : (4 : ℝ) ∈ Sᶜ := by simp [S]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hS.isOpen_compl.mem_nhds h4)
  let η := min 1 (ε / 2)
  have hη : η ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min one_pos (half_pos hε), min_le_left _ _⟩
  refine ⟨η, hη, fun d hd v hv hn => ?_⟩
  have hd₅ : d ≤ 5 := by linarith only [(abs_le.mp hd).1, hη.2]
  let u : band T 5 := ⟨v, level_le_band hd₅ hv⟩
  have hu : u ≠ 0 := fun h => hn (congrArg Subtype.val h)
  have hAu : u ∈ eigenspace A (Real.exp (-d)) := by
    apply mem_eigenspace_iff.mpr
    apply Subtype.ext
    exact mem_eigenspace_iff.mp hv
  have hdD : d ∈ D := hasEigenvalue_of_hasEigenvector (hasEigenvector_iff.mpr ⟨hAu, hu⟩)
  have hnear : d ∈ Metric.ball 4 ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]
    exact (hd.trans (min_le_right _ _)).trans_lt (half_lt_self hε)
  by_contra hne
  exact hball hnear ⟨hdD, by simpa only [mem_singleton_iff] using hne⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial
end
