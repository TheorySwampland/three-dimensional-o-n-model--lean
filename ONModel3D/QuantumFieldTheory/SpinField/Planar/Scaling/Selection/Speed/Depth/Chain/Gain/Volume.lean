module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Volume

/-! A nonnegative local weight can be kept while replacing two
more distant observations by their wall predictions. The three
free boxes need not have the same radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open Critical MeasureTheory StatisticalMechanics LayerBridge.Surface
open Stress.Fixed Stress.Fixed.Construction
open Equator.Window.Prediction (gap gap_cast gap_symm gap_triangle gap_le surround)
open Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Thermal.Exclusion.Wall.Prediction (Pin)
open NonGaussian (betaChi)
open Recovery.Layer.Match
open StatisticalMechanics renaming move → translated

variable {H : ℝ} {L r s : ℕ} {x y : Site}

theorem apart (h : r+s < gap x y) :
    Disjoint (translated x (box r)) (translated y (box s)) := by
  refine Finset.disjoint_left.mpr fun i hi hj => ?_
  have h₁ := gap_le.mpr hi
  have h₂ := gap_le.mpr hj
  have h₃ := gap_triangle x i y
  rw [gap_symm i y] at h₃
  omega

theorem product {ι : Type} [Fintype ι] (hH : 0 < H) (hp : Pin H)
    (r : ι → ℕ) (z : ι → Site) (F : ι → Observable) (hr : ∀ i, 1 ≤ r i)
    (hf : ∀ i, IsBoundedObservable (F i))
    (hs : ∀ i, DependsOn (F i) (box (r i) : Set Site))
    (hd : ∀ i j, i ≠ j → 4*r i + 4*r j < gap (z i) (z j))
    (hl : ∀ i, translated (z i) (box (4*r i)) ⊆ box (4*L)) :
    (∫ σ, ∏ i, |F i (StatisticalMechanics.shift (z i) σ)| ∂(freeCube L).toMeasure) ≤
      H^(Fintype.card ι) * ∏ i, ∫ σ, |F i σ| ∂(freeCube (r i)).toMeasure := by
  have h : WallGate.Family (box (4*L)) (fun i => translated (z i) (box (4*r i)))
      (fun i => translated (z i) (box (r i))) (fun i => translated (z i) (cubeWall (4*r i))) :=
    ⟨hl,fun i j hij => apart (hd i j hij),
      fun i => Finset.map_subset_map.mpr (Cut.box_subset (by omega)),
      fun _ => Finset.map_subset_map.mpr Finset.sdiff_subset,
      fun i => (Finset.disjoint_map _).mpr (WallGate.cube_disjoint (hr i)),
      fun i => Finset.inter_subset_left.trans (WallGate.moved_inside _ (by have := hr i; omega))⟩
  have hu := h.bounded_estimate NonGaussian.Threshold.betaChi_pos.le ⟨0,WallGate.origin_mem _⟩
    (C := fun _ => H) (F := fun i => F i ∘ StatisticalMechanics.shift (z i))
    (fun _ => hH) (fun i => (hp _ (hr i)).move_by (z i))
    (fun i => (hf i).translate (z i)) (fun i => shift_dependsOn (hs i) (z i))
  simp only [Function.comp_apply,Finset.prod_const,Finset.card_univ] at hu
  refine hu.trans_eq (congrArg (H^(Fintype.card ι) * ·) (Finset.prod_congr rfl fun i _ => ?_))
  exact WallGate.shifted_integral (hf i).1.abs (z i) (box (4*r i))

theorem updates (hr : 1 ≤ r) (hl : translated x (box (4*r)) ⊆ box (4*L)) :
    Updates betaChi (translated x (box (r-1))) (freeCube L) := by
  have hu : FreeExterior (freeCube L) (translated x (box (4*r))) :=
    FreeExterior.finite hl (exterior 0)
  have hs : neighborhood (translated x (box (r-1))) ⊆ translated x (box (4*r)) :=
    (surround x (r-1)).trans (Finset.map_subset_map.mpr (Cut.box_subset (by omega)))
  exact hu.region hs _ (Finset.Subset.refl _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
