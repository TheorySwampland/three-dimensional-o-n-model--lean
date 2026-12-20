module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence

/-! Finite test families in longitudinal-zero/sparse.md, lines 83–87.
Arzelà–Ascoli is applied on the closed ball, then each center is lifted
to a member of the original family defined on the whole space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open Metric Set
open scoped NNReal

theorem exists_bounded_net (E : Type*) [NormedAddCommGroup E] [ProperSpace E]
    (K : ℝ≥0) (L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (E → ℝ), (∀ f ∈ S, (∀ x, |f x| ≤ 1) ∧ LipschitzWith K f) ∧
      ∀ g : E → ℝ, (∀ x, |g x| ≤ 1) → LipschitzWith K g →
        ∃ f ∈ S, ∀ x, ‖x‖ ≤ L → |g x - f x| < ε := by
  classical
  let D := closedBall (0 : E) L
  let A := {f : E → ℝ | (∀ x, |f x| ≤ 1) ∧ LipschitzWith K f}
  let r : A → BoundedContinuousFunction D ℝ := fun f =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => f.val x.val, f.property.2.continuous.comp continuous_subtypeVal⟩
  have hr (f : Set.range r) : LipschitzWith K (fun x => f.val x) := by
    obtain ⟨f, g, rfl⟩ := f
    exact LipschitzWith.of_dist_le_mul fun x y => g.property.2.dist_le_mul x.val y.val
  have hc : IsCompact (closure (Set.range r)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-1) 1) isCompact_Icc _
      ?_ (LipschitzWith.uniformEquicontinuous _ K hr).equicontinuous
    rintro _ x ⟨g, rfl⟩
    exact abs_le.mp (g.property.1 x.val)
  obtain ⟨T, hT, hfin, hcover⟩ :=
    finite_approx_of_totallyBounded (hc.totallyBounded.subset subset_closure) ε hε
  choose p hp using fun t : T => hT t.property
  let := hfin.fintype
  refine ⟨Finset.univ.image fun t : T => (p t).val, ?_, ?_⟩
  · intro f hf
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hf
    exact (p t).property
  intro g hb hg
  let u : A := ⟨g, hb, hg⟩
  obtain ⟨f, hf, hu⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_range_self u))
  let t : T := ⟨f, hf⟩
  refine ⟨(p t).val, Finset.mem_image_of_mem _ (Finset.mem_univ t), ?_⟩
  intro x hx
  have hd : dist (r u) (r (p t)) < ε := by rw [hp t]; exact hu
  let y : D := ⟨x, by simpa [D, mem_closedBall] using hx⟩
  rw [← Real.dist_eq]
  exact (BoundedContinuousFunction.dist_coe_le_dist y).trans_lt hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
