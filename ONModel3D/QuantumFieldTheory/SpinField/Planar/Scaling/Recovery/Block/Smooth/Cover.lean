module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Smooth.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Cover
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith

/-! # A smooth cover of a compact subset of an open region -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Smooth

open Critical QFTInfra.Foundation Metric
open Recovery.Smooth (board)

structure Cover (U D : Set (Point 2)) (k : ℕ) (ι : Type) (r : ℝ) where
  point : ι → Point 2
  tag : Point 2 → ι
  test : ι → RealTest
  positive : 0 < r
  near : ∀ x ∈ U, dist x (point (tag x)) ≤ 3*r
  inside : ∀ i, closedBall (point i) r ⊆ D
  input : ∀ x ∈ U, ‖x‖ ≤ (k:ℝ)+1
  output : ∀ i, ∀ x ∈ closedBall (point i) r, ‖x‖ ≤ (k:ℝ)+1
  support : ∀ i, tsupport ⇑(test i) ⊆ closedBall (point i) r
  core : ∀ i, ∀ x ∈ closedBall (point i) (r/2), test i x = 1
  bound : ∀ i x, test i x ∈ Set.Icc (0:ℝ) 1

variable {U D : Set (Point 2)} {k : ℕ} {ι : Type} {r : ℝ}

theorem exists_cover (hu : IsCompact U) (hn : U.Nonempty) (hk : ∀ x ∈ U, ‖x‖ ≤ (k:ℝ))
    (hr : 0 < r) (hr' : r ≤ 1) (hd : cthickening r U ⊆ D) :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty (Cover U D k ι r) := by
  classical
  obtain ⟨T,hT,hfin,hcov⟩ := hu.finite_cover_balls hr
  let I := ↥hfin.toFinset
  have hh (x : Point 2) (hx : x ∈ U) : ∃ i : I, dist x i.val ≤ 3*r := by
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hcov hx)
    exact ⟨⟨y,hfin.mem_toFinset.mpr hy⟩,by linarith only [hr,mem_ball.mp hxy]⟩
  obtain ⟨c,hc⟩ := hn
  let tag (x : Point 2) : I := if hx : x ∈ U then (hh x hx).choose else (hh c hc).choose
  let b (i : I) : ContDiffBump i.val := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let f (i : I) : RealTest := (b i).hasCompactSupport.toSchwartzMap (b i).contDiff
  refine ⟨I,inferInstance,⟨⟨Subtype.val,tag,f,hr,?_,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · intro x hx
    rw [show tag x = (hh x hx).choose from dite_eq_left hx]
    exact (hh x hx).choose_spec
  · intro i
    exact (closedBall_subset_cthickening (hT (hfin.mem_toFinset.mp i.property)) r).trans hd
  · exact fun x hx => (hk x hx).trans (le_add_of_nonneg_right zero_le_one)
  · intro i x hx
    have h := mem_closedBall.mp hx
    rw [dist_eq_norm] at h
    exact (norm_le_norm_sub_add x i.val).trans
      ((add_le_add (h.trans hr') (hk i.val (hT (hfin.mem_toFinset.mp i.property)))).trans_eq
        (add_comm ..))
  · exact fun i => (b i).tsupport_eq.subset
  · exact fun i x hx => (b i).one_of_mem_closedBall hx
  exact fun i x => ⟨(b i).nonneg' x,(b i).le_one⟩

namespace Cover

variable (T : Cover U D k ι r)

include T in
theorem included {a : Spacing} {x : Site} (hx : location a x ∈ U) :
    x ∈ board (fine k a) := on_board (T.input _ hx)

theorem close {x y : Point 2} (hx : x ∈ U) (hy : T.test (T.tag x) y ≠ 0) :
    dist x y ≤ 4*r := by
  have hh := mem_closedBall.mp (T.support _ (subset_tsupport _ hy))
  linarith only [T.near x hx,hh,dist_triangle_right x y (T.point (T.tag x))]

end Cover

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Smooth
end
