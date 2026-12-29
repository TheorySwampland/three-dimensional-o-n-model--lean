module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.Compactness.Compact

/-! A fixed ultrafilter chooses compatible weak limits for all
coordinates of a bounded prediction. Convex closed constraints
survive the same limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open Filter
open scoped InnerProductSpace Topology

variable {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def WeakLimit (l : Filter α) (x : α → E) (y : E) : Prop :=
  ∀ L : E →L[ℝ] ℝ, Tendsto (fun i => L (x i)) l (𝓝 (L y))

theorem WeakLimit.mem_closed {l : Filter α} [l.NeBot] {x : α → E} {y : E}
    (hl : WeakLimit l x y) {C : Set E} (hC : Convex ℝ C) (hc : IsClosed C)
    (hx : ∀ᶠ i in l, x i ∈ C) : y ∈ C := by
  have ht : Tendsto (fun i => toWeakSpace ℝ E (x i)) l (𝓝 (toWeakSpace ℝ E y)) :=
    (WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℝ E).flip
      (separatingDual_iff_injective.mp inferInstance)).mpr hl
  have hclosed : IsClosed (toWeakSpace ℝ E '' C) := by
    rw [← hc.closure_eq, hC.toWeakSpace_closure ℝ]
    exact isClosed_closure
  obtain ⟨z,hz,he⟩ := hclosed.mem_of_tendsto ht (hx.mono fun i hi => ⟨x i,hi,rfl⟩)
  exact (toWeakSpace ℝ E).injective he ▸ hz

theorem exists_weak_limit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (u : Ultrafilter α) (x : α → H) {B : ℝ}
    (hB : ∀ᶠ i in (u : Filter α), ‖x i‖ ≤ B) :
    ∃ y, WeakLimit (u : Filter α) x y := by
  let D := InnerProductSpace.toDual ℝ H
  let g (i : α) := (D (x i)).toWeakDual
  have hm : WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) B ∈ u.map g := by
    apply Ultrafilter.mem_map.mpr
    filter_upwards [hB] with i hi
    simpa only [Set.mem_preimage,g,StrongDual.toStrongDual_toWeakDual,
      Metric.mem_closedBall,dist_zero_right,D.norm_map] using hi
  obtain ⟨v,_,hv⟩ := IsCompact.ultrafilter_le_nhds'
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) B) (u.map g) hm
  let y := D.symm v.toStrongDual
  have hy : (D y).toWeakDual = v := by
    rw [show D y = v.toStrongDual from D.apply_symm_apply _,WeakDual.toWeakDual_toStrongDual]
  have ht : Tendsto g (u : Filter α) (𝓝 v) := hv
  refine ⟨y,fun L => ?_⟩
  obtain ⟨z,rfl⟩ := D.surjective L
  have he := (WeakDual.eval_continuous z).tendsto v |>.comp ht
  rw [← hy] at he
  change Tendsto (fun i => ⟪x i,z⟫_ℝ) (u : Filter α) (𝓝 ⟪y,z⟫_ℝ) at he
  change Tendsto (fun i => ⟪z,x i⟫_ℝ) (u : Filter α) (𝓝 ⟪z,y⟫_ℝ)
  simpa only [real_inner_comm z] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
end
