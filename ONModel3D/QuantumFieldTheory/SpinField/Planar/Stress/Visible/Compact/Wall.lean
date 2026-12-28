module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Product

/-!
# Independent lattice radii for separated walls

Each observation uses its own free cube. The comparison is made once
for the entire family of disjoint enlarged cubes. Its constant per
observation is the same inner twist cost at every radius.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Construction Construction.WallGate
open scoped Topology
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {m : ℕ}
    {x : Fin m → Site} {q : Fin m → ℕ} {C : ℝ}

/-- Tenfold enlargements are separated, without a common choice of radius. -/
def ApartAt (x : Fin m → Site) (q : Fin m → ℕ) : Prop :=
  Pairwise fun i j => 10 * ((q i : ℝ) + q j) < dist (x i) (x j)

private theorem near (a z : Site) (q : ℕ) (h : z ∈ move a (box (4 * q))) :
    dist a z ≤ 4 * (q : ℝ) := by
  have hk : z - a ∈ box (4 * q) := (mem_move a _).mp (by simpa using h)
  rw [dist_comm, dist_eq_norm]
  simpa only [dist_zero_right, Nat.cast_mul, Nat.cast_ofNat] using Critical.box_dist_le hk

theorem ApartAt.disjoint (hx : ApartAt x q) :
    Pairwise fun i j => Disjoint (move (x i) (box (4 * q i))) (move (x j) (box (4 * q j))) := by
  intro i j hij
  refine Finset.disjoint_left.mpr fun z hi hj => ?_
  have ht := dist_triangle (x i) z (x j)
  rw [dist_comm z] at ht
  linarith only [ht, hx hij, near _ _ _ hi, near _ _ _ hj,
    Nat.cast_nonneg (α := ℝ) (q i), Nat.cast_nonneg (α := ℝ) (q j)]

theorem ApartAt.family (hx : ApartAt x q) (hq : ∀ i, 0 < q i) :
    ∀ᶠ N in atTop, WallGate.Family (box N) (fun i => move (x i) (box (4 * q i)))
      (fun i => move (x i) (box (q i))) (fun i => move (x i) (cubeWall (4 * q i))) := by
  have hs : ∀ᶠ N in atTop, ∀ i, move (x i) (box (4 * q i)) ⊆ box N :=
    eventually_all.mpr fun _ => eventually_subset_box _
  filter_upwards [hs] with N hN
  exact ⟨hN, hx.disjoint, fun i => Finset.map_subset_map.mpr (Critical.Cut.box_subset (by omega)),
    fun _ => Finset.map_subset_map.mpr Finset.sdiff_subset,
    fun i => (Finset.disjoint_map _).mpr (cube_disjoint (hq i)),
    fun i => Finset.inter_subset_left.trans (moved_inside _ (by have := hq i; omega))⟩

theorem ApartAt.walls (hx : ApartAt x q) (hν : IsFreeBoundaryState betaChi ν)
    (hC : 0 < C) (hq : ∀ i, 0 < q i)
    (hc : ∀ i, Cost betaChi (box (4 * q i)) (box (q i)) (cubeWall (4 * q i)) C)
    {F : Fin m → Observable} (hf : ∀ i, IsBoundedObservable (F i))
    (hd : ∀ i, DependsOn (F i) (cubeWall (q i) : Set Site)) :
    (∫ σ, |boxWord x F σ| ∂ν.toMeasure) ≤
      C ^ m * ∏ i, ∫ σ, |F i σ| ∂(freeCube (q i)).toMeasure := by
  let D := fun i => move (x i) (box (4 * q i))
  let S := fun i => move (x i) (box (q i))
  let Y := fun i σ => F i (shift (x i) σ)
  have hy (i) : IsBoundedObservable (Y i) := by
    obtain ⟨h, M, hM⟩ := hf i
    exact ⟨h.comp (continuous_shift _).measurable, M, fun σ => hM _⟩
  have hl (i) : DependsOn (Y i) (S i : Set Site) := fun _ _ hh =>
    hd i fun u hu => hh _ ((mem_move _ _).mpr (Finset.mem_sdiff.mp hu).1)
  have ht := (isFreeBoundaryState_iff_tendsto _ _ (fun _ => exterior 0)).mp hν
  have hb := limit_estimate NonGaussian.Threshold.betaChi_pos.le
    (fun N => ⟨0, origin_mem N⟩) (C := fun _ => C) (fun _ => hC) ht
    (μ := fun i => volumeLaw betaChi (D i) 0 (exterior 0))
    (fun _ => tendsto_const_nhds) (hx.family hq)
    (Eventually.of_forall fun _ _ => Set.inter_subset_left)
    (Eventually.of_forall fun _ i => (hc i).move_by (x i)) hy hl
  simp only [boxWord, Finset.abs_prod]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hb
  exact hb.trans_eq (congrArg (_ * ·) (Finset.prod_congr rfl fun i _ =>
    shifted_integral (hf i).1.abs (x i) (box (4 * q i))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact
end
