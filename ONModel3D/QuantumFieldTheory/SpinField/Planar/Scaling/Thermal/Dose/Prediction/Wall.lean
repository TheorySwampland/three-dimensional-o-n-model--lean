module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ShiftedBox
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! Joint comparison of critical walls with different radii. The
comparison costs one copy of the pinning constant per observed wall,
uniformly in the number of walls and the ratios of their radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction

open Critical Filter MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist QFTInfra.Foundation
open QFTInfra.Lattice.MaximalCorrelation (translate)

variable {I : Type} [Fintype I] {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {z : I → Site} {r : I → ℕ} {C : ℝ} {F : I → Observable}

def Apart (z : I → Site) (r : I → ℕ) : Prop :=
  Pairwise fun i j => 4 * (r i : ℝ) + 4 * (r j : ℝ) < dist (z i) (z j)

omit [Fintype I] in
theorem disjoint (hz : Apart z r) : Pairwise fun i j =>
    Disjoint (move (z i) (box (4 * r i))) (move (z j) (box (4 * r j))) := by
  have near (i : I) (x : Site) (h : x ∈ move (z i) (box (4 * r i))) :
      dist (z i) x ≤ 4 * (r i : ℝ) := by
    have hm : x - z i ∈ box (4 * r i) := (mem_move (z i) _).mp (by simpa using h)
    rw [dist_comm,dist_eq_norm]
    simpa only [dist_zero_right,Nat.cast_mul,Nat.cast_ofNat] using box_dist_le hm
  intro i j hij
  refine Finset.disjoint_left.mpr fun x hi hj => ?_
  have hd := dist_triangle (z i) x (z j)
  rw [dist_comm x] at hd
  exact (hz hij).not_ge (hd.trans (add_le_add (near i x hi) (near j x hj)))

theorem family (hz : Apart z r) (hr : ∀ i, 0 < r i) :
    ∀ᶠ m in atTop, Family (box m) (fun i => move (z i) (box (4 * r i)))
      (fun i => move (z i) (box (r i))) (fun i => move (z i) (cubeWall (4 * r i))) := by
  have hs : ∀ᶠ m in atTop, ∀ i, move (z i) (box (4 * r i)) ⊆ box m :=
    eventually_all.mpr fun _ => eventually_subset_box _
  filter_upwards [hs] with m hm
  exact ⟨hm, disjoint hz, fun i => Finset.map_subset_map.mpr (Cut.box_subset (by omega)),
    fun _ => Finset.map_subset_map.mpr Finset.sdiff_subset,
    fun i => (Finset.disjoint_map _).mpr (cube_disjoint (hr i)),
    fun i => Finset.inter_subset_left.trans (moved_inside _ (by have := hr i; omega))⟩

theorem wall (hν : IsFreeBoundaryState betaChi ν)
    (hC : 0 < C) (hr : ∀ i, 0 < r i)
    (hc : ∀ i, Cost betaChi (box (4 * r i)) (box (r i)) (cubeWall (4 * r i)) C)
    (hz : Apart z r) (hf : ∀ i, IsBoundedObservable (F i))
    (hd : ∀ i, DependsOn (F i) (cubeWall (r i) : Set Site)) :
    (∫ σ, ∏ i, |F i (translate (z i) σ)| ∂ν.toMeasure) ≤
      ∏ i, C * ∫ σ, |F i σ| ∂(freeCube (r i)).toMeasure := by
  let S := fun i => move (z i) (box (r i))
  let Y := fun i σ => F i (shift (z i) σ)
  have hy (i) : IsBoundedObservable (Y i) := (hf i).translate (z i)
  have hl (i) : DependsOn (Y i) (S i : Set Site) := fun _ _ hh =>
    hd i fun u hu => hh _ ((mem_move _ _).mpr (Finset.mem_sdiff.mp hu).1)
  have ht := (isFreeBoundaryState_iff_tendsto _ _ (fun _ => exterior 0)).mp hν
  have hb := limit_estimate NonGaussian.Threshold.betaChi_pos.le
    (fun m => ⟨0, origin_mem m⟩) (C := fun _ => C) (fun _ => hC) ht
    (μ := fun i => volumeLaw betaChi (move (z i) (box (4 * r i))) 0 (exterior 0))
    (fun _ => tendsto_const_nhds) (family hz hr)
    (Eventually.of_forall fun _ _ => Set.inter_subset_left)
    (Eventually.of_forall fun _ i => (hc i).move_by (z i)) hy hl
  rw [Finset.prod_mul_distrib]
  exact hb.trans_eq (congrArg (_ * ·) (Finset.prod_congr rfl fun i _ =>
    shifted_integral (hf i).1.abs (z i) (box (4 * r i))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction
end
