module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Mark

/-!
The pinned reference-box comparison for a finite ambient free law.
The local observation need only read sites inside its own reference box.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Stress.Fixed
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh.Root
open scoped Classical

private theorem integral_background {β : ℝ} {Λ : Finset Site} {X : Observable}
    (τ σ : SpinConfiguration 2) (hm : Measurable X) (hd : DependsOn X (Λ : Set Site)) :
    (∫ x, X x ∂(volumeLaw β Λ 0 τ).toMeasure) =
      ∫ x, X x ∂(volumeLaw β Λ 0 σ).toMeasure := by
  simp only [volumeLaw, ProbabilityMeasure.toMeasure_map]
  rw [integral_map (continuous_fill _ _).measurable.aemeasurable hm.aestronglyMeasurable,
    integral_map (continuous_fill _ _).measurable.aemeasurable hm.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun η => hd fun x hx => by
    simp only [fillRegion, dite_eq_left (show x ∈ Λ from hx)])

/-- Bound separated nonnegative mark products under any enclosing finite free volume. -/
theorem comparison (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (c : Site) (S Λ : Finset Site),
      (S : Set Site).Pairwise (fun i j => 64 < ‖i - j‖) →
      (∀ v ∈ S, move (Block.center c L v) (box (4 * (5 * Block.width L))) ⊆ Λ) →
      ∀ f : Site → Observable, (∀ v ∈ S, IsBoundedObservable (f v)) →
      (∀ v ∈ S, DependsOn (f v) (move (Block.center c L v) (box (5 * Block.width L)) : Set Site)) →
      (∫ σ, ∏ v ∈ S, |f v σ| ∂(XY.freeLaw betaChi Λ).toMeasure) ≤
        ∏ v ∈ S, C * ∫ σ, |f v σ| ∂(Block.law (Block.center c L v) (5 * Block.width L)).toMeasure := by
  obtain ⟨C, hC, hCost⟩ := WallGate.cost_inner ht
  refine ⟨C, hC, ?_⟩
  intro L c S Λ hS hΛ f hf hd
  let r := 5 * Block.width L
  have hr : 2 ≤ r := by have := Block.width_pos L; unfold r; omega
  have hfam : WallGate.Family Λ
      (fun i : ↥S => move (Block.center c L i) (box (4 * r)))
      (fun i : ↥S => move (Block.center c L i) (box r))
      (fun i : ↥S => move (Block.center c L i) (cubeWall (4 * r))) :=
    ⟨fun i => hΛ i i.property, Block.separate c L hS,
      fun _ => Finset.map_subset_map.mpr (Critical.Cut.box_subset (by omega)),
      fun _ => Finset.map_subset_map.mpr Finset.sdiff_subset,
      fun _ => (Finset.disjoint_map _).mpr (WallGate.cube_disjoint (by omega)),
      fun _ => Finset.inter_subset_left.trans (WallGate.moved_inside _ (by omega))⟩
  by_cases hne : Λ.Nonempty
  · obtain ⟨o, ho⟩ := hne
    have hdep : DependsOn (fun σ => ∏ v ∈ S, |f v σ|) (Λ : Set Site) := by
      intro σ τ hEq
      refine Finset.prod_congr rfl fun v hv => congrArg abs (hd v hv fun x hx => ?_)
      exact hEq x (hfam.contains ⟨v, hv⟩ (hfam.observed ⟨v, hv⟩ hx))
    have hm : Measurable (fun σ => ∏ v ∈ S, |f v σ|) :=
      Finset.measurable_fun_prod _ fun v hv => (hf v hv).1.abs
    have hInt := integral_background (β := betaChi) XY.aligned (exterior 0) hm hdep
    change (∫ σ, ∏ v ∈ S, |f v σ| ∂(volumeLaw betaChi Λ 0 XY.aligned).toMeasure) ≤ _
    rw [hInt, Finset.prod_mul_distrib]
    have hFun : (fun σ => ∏ v ∈ S, |f v σ|) = fun σ => ∏ v : ↥S, |f v σ| :=
      funext fun σ => (Finset.prod_coe_sort S (fun v => |f v σ|)).symm
    rw [hFun, ← Finset.prod_coe_sort S (fun _ => C),
      ← Finset.prod_coe_sort S
        (fun v => ∫ σ, |f v σ| ∂(Block.law (Block.center c L v) (5 * Block.width L)).toMeasure)]
    exact hfam.bounded_estimate NonGaussian.Threshold.betaChi_pos.le ⟨o, ho⟩
      (C := fun _ => C) (fun _ => hC) (fun i => (hCost r hr).move_by (Block.center c L i))
      (F := fun i => f i) (fun i => hf i i.property) (fun i => hd i i.property)
  · have hEmpty : S = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨v, hv⟩
      apply hne
      refine ⟨Block.center c L v, hΛ v hv ?_⟩
      simpa using (mem_move (Block.center c L v) 0).mpr (WallGate.origin_mem (4 * r))
    simp [hEmpty, probReal_univ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match
end
