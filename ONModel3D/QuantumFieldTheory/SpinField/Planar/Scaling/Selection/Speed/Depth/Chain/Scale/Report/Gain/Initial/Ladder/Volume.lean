module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Comparison
import Mathlib.Tactic.Linarith

/-! Separated local readings in an arbitrary finite volume with free
boundary. The joint mean is bounded by the product of the means in the
free boxes of the single readings, as for the infinite volume state. The
same holds for the local errors of any report of the spins. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Recovery.Letter (Sensor Word)
open scoped ProbabilityTheory

local notation "Ω" => SpinConfiguration 2

/-- The free state of a finite volume. -/
@[expose] noncomputable def freeVolume (Λ : Finset Site) : ProbabilityMeasure Ω :=
  volumeLaw betaChi Λ 0 (exterior 0)

theorem volume_comparison (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Λ : Finset Site) (L : ℕ) (c : Site) (S : Finset Site),
      (S : Set Site).Pairwise (fun i j => 64 < ‖i - j‖) →
      (∀ v ∈ S, move (center c L v) (box (4 * (5 * width L))) ⊆ Λ) →
      ∀ f : Site → Observable, (∀ v ∈ S, IsBoundedObservable (f v)) →
      (∀ v ∈ S, DependsOn (f v) (move (center c L v) (box (5 * width L)) : Set Site)) →
      (∫ σ, ∏ v ∈ S, |f v σ| ∂(freeVolume Λ).toMeasure) ≤
        ∏ v ∈ S, C * ∫ σ, |f v σ| ∂(Block.law (center c L v) (5 * width L)).toMeasure := by
  obtain ⟨C,hC,hcost⟩ := WallGate.cost_inner ht
  refine ⟨C,hC,?_⟩
  intro Λ L c S hS hΛ f hf hd
  rcases S.eq_empty_or_nonempty with rfl | ⟨v₀,hv₀⟩
  · simp
  let r := 5 * width L
  have hr : 2 ≤ r := by have := Block.width_pos L; unfold r; omega
  have h : WallGate.Family Λ (fun i : ↥S => move (center c L i) (box (4 * r)))
      (fun i : ↥S => move (center c L i) (box r))
      (fun i : ↥S => move (center c L i) (cubeWall (4 * r))) :=
    ⟨fun i => hΛ i i.property,Block.separate c L hS,
      fun _ => Finset.map_subset_map.mpr (Critical.Cut.box_subset (by omega)),
      fun _ => Finset.map_subset_map.mpr Finset.sdiff_subset,
      fun _ => (Finset.disjoint_map _).mpr (WallGate.cube_disjoint (by omega)),
      fun _ => Finset.inter_subset_left.trans (WallGate.moved_inside _ (by omega))⟩
  have ho : center c L v₀ + 0 ∈ Λ := hΛ v₀ hv₀ ((mem_move _ _).mpr (WallGate.origin_mem _))
  have hb := h.bounded_estimate NonGaussian.Threshold.betaChi_pos.le ⟨_,ho⟩
    (C := fun _ => C) (F := fun i : ↥S => f i) (fun _ => hC)
    (fun i => (hcost r hr).move_by (center c L i)) (fun i => hf _ i.property)
    (fun i => hd _ i.property)
  rw [← Finset.prod_mul_distrib] at hb
  simp only [← Finset.prod_coe_sort S]
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
