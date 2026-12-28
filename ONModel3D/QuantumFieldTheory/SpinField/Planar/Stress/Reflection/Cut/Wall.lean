module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Limit
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ShiftedBox

/-!
# Joint control of separated lattice walls

For fixed radius and centers take the thermodynamic limit first.
The exponent of the comparison constant is the number of observations.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r : ℕ} {x : Fin n → Site}

theorem moved_inside (a : Site) (hr : 0 < r) :
    neighborhood (move a (box r) \ move a (cubeWall r)) ⊆ move a (box r) := by
  unfold move
  rw [← Finset.map_sdiff]
  exact (XY.Current.Packing.neighborhood_move_subset a _).trans
    (Finset.map_subset_map.mpr (cube_inside hr))

theorem apart_disjoint (hx : Apart x r) :
    Pairwise fun i j => Disjoint (move (x i) (box (4 * r))) (move (x j) (box (4 * r))) := by
  have near (a z : Site) (h : z ∈ move a (box (4 * r))) : dist a z ≤ 4 * (r : ℝ) := by
    have hk : z - a ∈ box (4 * r) := (mem_move a _).mp (by simpa using h)
    rw [dist_comm, dist_eq_norm]
    simpa only [dist_zero_right, Nat.cast_mul, Nat.cast_ofNat] using Critical.box_dist_le hk
  intro i j hij
  refine Finset.disjoint_left.mpr fun z hi hj => ?_
  have ht := dist_triangle (x i) z (x j)
  rw [dist_comm z] at ht
  linarith [hx hij, near _ _ hi, near _ _ hj, Nat.cast_nonneg (α := ℝ) r]

theorem apart_family (hx : Apart x r) (hr : 0 < r) :
    ∀ᶠ m in atTop, Family (box m) (fun i => move (x i) (box (4 * r)))
      (fun i => move (x i) (box r)) (fun i => move (x i) (cubeWall (4 * r))) := by
  have hs : ∀ᶠ m in atTop, ∀ i, move (x i) (box (4 * r)) ⊆ box m :=
    eventually_all.mpr fun _ => eventually_subset_box _
  filter_upwards [hs] with m hm
  exact ⟨hm, apart_disjoint hx, fun _ => Finset.map_subset_map.mpr (Critical.Cut.box_subset (by omega)),
    fun _ => Finset.map_subset_map.mpr Finset.sdiff_subset,
    fun _ => (Finset.disjoint_map _).mpr (cube_disjoint hr),
    fun _ => Finset.inter_subset_left.trans (moved_inside _ (by omega))⟩

theorem shifted_integral {F : Observable} (hf : Measurable F) (a : Site) (D : Finset Site) :
    (∫ σ, F (shift a σ) ∂(volumeLaw betaChi (move a D) 0 (exterior 0)).toMeasure) =
      ∫ σ, F σ ∂(volumeLaw betaChi D 0 (exterior 0)).toMeasure := by
  have he := XY.translate_free_volume (N := 2) betaChi a D (exterior 0)
  rw [show shift a (exterior (N := 2) 0) = exterior 0 from rfl] at he
  rw [← he, StatisticalMechanics.translate, ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_shift a).measurable.aemeasurable hf.aestronglyMeasurable]

theorem wall_bound (hν : IsFreeBoundaryState betaChi ν)
    {C : ℝ} (hC : 0 < C) (hr : 0 < r)
    (hc : Cost betaChi (box (4 * r)) (box r) (cubeWall (4 * r)) C)
    (hx : Apart x r) : WallBound ν x r (C ^ n) := by
  intro F hf hd
  let D := fun i => move (x i) (box (4 * r))
  let S := fun i => move (x i) (box r)
  let Y := fun i σ => F i (shift (x i) σ)
  have hy (i) : IsBoundedObservable (Y i) := by
    obtain ⟨h, M, hM⟩ := hf i
    exact ⟨h.comp (continuous_shift _).measurable, M, fun σ => hM _⟩
  have hl (i) : DependsOn (Y i) (S i : Set Site) := fun _ _ hh =>
    hd i fun u hu => hh _ ((mem_move _ _).mpr (Finset.mem_sdiff.mp hu).1)
  have ht := (isFreeBoundaryState_iff_tendsto _ _ (fun _ => exterior 0)).mp hν
  have hc' := limit_estimate NonGaussian.Threshold.betaChi_pos.le
    (fun m => ⟨0, origin_mem m⟩) (C := fun _ => C) (fun _ => hC) ht
    (μ := fun i => volumeLaw betaChi (D i) 0 (exterior 0))
    (fun _ => tendsto_const_nhds) (apart_family hx hr)
    (Eventually.of_forall fun _ _ => Set.inter_subset_left)
    (Eventually.of_forall fun _ i => hc.move_by (x i)) hy hl
  simp only [boxWord, Finset.abs_prod]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hc'
  exact hc'.trans_eq (congrArg (_ * ·) (Finset.prod_congr rfl fun i _ =>
    shifted_integral (hf i).1.abs (x i) (box (4 * r))))

theorem wallComparison_of_cost (hν : IsFreeBoundaryState betaChi ν)
    (hc : ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop,
      Cost betaChi (box (4 * r)) (box r) (cubeWall (4 * r)) C) : WallComparison ν := by
  obtain ⟨C, hC, h⟩ := hc
  intro n
  refine ⟨C ^ n, pow_pos hC n, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with r hr hr' x hx
  exact wall_bound hν hC hr' hr hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate
end
