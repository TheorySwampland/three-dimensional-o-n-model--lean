module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Wall.Local

/-! Compare all children in the same finite free volume. The enlarged cubes may have different radii, and containment allows equality at the outer boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact

open Critical NonGaussian MeasureTheory
open Construction Construction.WallGate
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist
open Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Wall (positive_prediction)
open scoped Classical

variable {m R : ℕ} {x : Fin m → Site} {q : Fin m → ℕ}
    {X : Fin m → Observable} {C : ℝ}

theorem ApartAt.enclosed_family (hx : ApartAt x q) (hq : ∀ i, 0 < q i)
    (hR : ∀ i, move (x i) (box (4*q i)) ⊆ box (4*R)) :
    WallGate.Family (box (4*R)) (fun i => move (x i) (box (4*q i)))
      (fun i => move (x i) (box (q i))) (fun i => move (x i) (cubeWall (4*q i))) := by
  refine ⟨hR,hx.disjoint,fun i => ?_,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · exact Finset.map_subset_map.mpr (Critical.Cut.box_subset (by omega))
  · exact Finset.map_subset_map.mpr Finset.sdiff_subset
  · exact (Finset.disjoint_map _).mpr (cube_disjoint (hq i))
  exact Finset.inter_subset_left.trans (moved_inside _ (by have := hq i; omega))

theorem ApartAt.free_product (hx : ApartAt x q) (hq : ∀ i, 0 < q i)
    (hR : ∀ i, move (x i) (box (4*q i)) ⊆ box (4*R))
    (hC : 0 < C)
    (hc : ∀ i, Cost betaChi (box (4*q i)) (box (q i)) (cubeWall (4*q i)) C)
    (hb : ∀ i, IsBoundedObservable (X i))
    (hs : ∀ i, DependsOn (X i) (box (q i) : Set Site)) :
    (∫ σ, |boxWord x X σ| ∂(freeCube R).toMeasure) ≤
      C^m * ∏ i, ∫ σ, |X i σ| ∂(freeCube (q i)).toMeasure := by
  let Y := fun i => X i ∘ shift (x i)
  have hy (i) : IsBoundedObservable (Y i) := (hb i).translate _
  have hd (i) : DependsOn (Y i) (move (x i) (box (q i)) : Set Site) :=
    shift_dependsOn (hs i) _
  have h := (hx.enclosed_family hq hR).bounded_estimate
    NonGaussian.Threshold.betaChi_pos.le ⟨0,WallGate.origin_mem _⟩
    (C := fun _ => C) (fun _ => hC) (fun i => (hc i).move_by (x i)) hy hd
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  simp only [boxWord,Finset.abs_prod]
  exact h.trans_eq (congrArg (_ * ·) (Finset.prod_congr rfl fun i _ =>
    shifted_integral (hb i).1.abs (x i) (box (4*q i))))

theorem enclosed (ht : Current.BoundedTwist) :
    ∃ C > (0:ℝ), ∀ {m : ℕ} {x : Fin m → Site} {q : Fin m → ℕ}
      {X : Fin m → Observable} {R : ℕ},
      0 < R → (∀ i, 2 ≤ q i) → ApartAt x q →
      (∀ i, move (x i) (box (4*q i)) ⊆ box R) →
      (∀ i, IsBoundedObservable (X i)) →
      (∀ i, DependsOn (X i) (box (q i) : Set Site)) →
      (∀ i σ, 0 ≤ X i σ) →
      prediction (boxWord x X) R ≤ C^m * ∏ i, prediction (X i) (q i) := by
  obtain ⟨C,hC,hc⟩ := cost_inner ht
  refine ⟨C,hC,?_⟩
  intro m x q X R hr hq hx hR hb hs hp
  have hq' (i) := lt_of_lt_of_le (by decide : 0 < 2) (hq i)
  have hw : IsBoundedObservable (boxWord x X) := Transfer.group_bounded hb x _
  refine (prediction_le_integral hr hw.1 (hw.integrable _)).trans ?_
  have h := hx.free_product (R := R) hq'
    (fun i => (hR i).trans (Critical.Cut.box_subset (by omega))) hC
    (fun i => hc _ (hq i)) hb hs
  refine h.trans_eq (congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_))
  rw [positive_prediction (hq' i) (hb i) (hp i)]
  exact integral_congr_ae (.of_forall fun σ => abs_of_nonneg (hp i σ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact
end
