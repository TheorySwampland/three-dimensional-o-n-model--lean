module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalZero
import Mathlib.Tactic.Linarith

/-! Split a compact nonnegative test at a prescribed scale. The sum over
the neighbors of any one cell stays below the original test and has
support of diameter at most six times the cell radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Contact

open Critical QFTInfra.Foundation
open OrderedPhase.Wick (exists_partition_bump exists_tile_window sum_testMul_tile
  tile tile_apply tsupport_tile_subset testMul testMul_apply tsupport_testMul_left)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

structure Window (f : RealTest) (r : ℝ) where
  sites : Finset Site
  cell : Site → RealTest
  center : Site → Point 2
  nonneg : ∀ k x, 0 ≤ cell k x
  sum : ∑ k ∈ sites, cell k = f
  support : ∀ k, tsupport ⇑(cell k) ⊆ Metric.closedBall (center k) r

variable {f : RealTest} {r : ℝ}

theorem exists_window (hf : ∀ x, 0 ≤ f x) (hc : HasCompactSupport ⇑f) (hr : 0 < r) :
    Nonempty (Window f r) := by
  obtain ⟨ψ, _, hp, hout, hs⟩ := exists_partition_bump
  obtain ⟨_, _, hw⟩ := exists_tile_window ψ hout hs hc.isCompact
  let ε := min 1 (r/2)
  have hε : 0 < ε := lt_min one_pos (half_pos hr)
  obtain ⟨s, _, hsum⟩ := hw ε hε (min_le_left _ _)
  refine ⟨⟨s, fun k => testMul (tile ψ ε hε k) f, latticePoint ε, ?_,
    sum_testMul_tile f hsum, ?_⟩⟩
  · intro k x
    rw [testMul_apply, tile_apply]
    exact mul_nonneg (hp _).1 (hf x)
  · have he : 2 * ε ≤ r := by linarith only [show ε ≤ r/2 from min_le_right _ _]
    exact fun k => (tsupport_testMul_left _ _).trans
      ((tsupport_tile_subset hout hε k).trans (Metric.closedBall_subset_closedBall he))

namespace Window

variable (w : Window f r)

theorem compact (k : Site) : HasCompactSupport ⇑(w.cell k) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (w.support k)

theorem sum_apply_eq (x : Point 2) : ∑ k ∈ w.sites, w.cell k x = f x := by
  rw [← sum_apply, w.sum]

theorem cell_le {k : Site} (hk : k ∈ w.sites) (x : Point 2) : w.cell k x ≤ f x :=
  (Finset.single_le_sum (fun j _ => w.nonneg j x) hk).trans_eq (w.sum_apply_eq x)

theorem disjoint {k l : Site} (h : ¬ dist (w.center k) (w.center l) ≤ 2 * r) :
    Disjoint (tsupport ⇑(w.cell k)) (tsupport ⇑(w.cell l)) := by
  refine Set.disjoint_left.mpr fun x hx hy => h ?_
  rw [two_mul]
  exact (dist_triangle_left _ _ x).trans (add_le_add
    (Metric.mem_closedBall.mp (w.support k hx)) (Metric.mem_closedBall.mp (w.support l hy)))

/-- Sum of the cells which could meet the given cell. -/
def neighbors (k : Site) : RealTest :=
  ∑ l ∈ w.sites with dist (w.center k) (w.center l) ≤ 2 * r, w.cell l

theorem neighbors_nonneg (k : Site) (x : Point 2) : 0 ≤ w.neighbors k x := by
  rw [neighbors, sum_apply]
  exact Finset.sum_nonneg fun l _ => w.nonneg l x

theorem neighbors_le (k : Site) (x : Point 2) : w.neighbors k x ≤ f x := by
  rw [neighbors, sum_apply, ← w.sum_apply_eq x]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun l _ _ => w.nonneg l x

theorem neighbors_support (k : Site) :
    tsupport ⇑(w.neighbors k) ⊆ Metric.closedBall (w.center k) (3 * r) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  change w.neighbors k x ≠ 0 at hx
  rw [neighbors, sum_apply] at hx
  obtain ⟨l, hl, hxl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  have hkl := (Finset.mem_filter.mp hl).2
  have hdist := Metric.mem_closedBall.mp (w.support l (subset_tsupport _ hxl))
  rw [Metric.mem_closedBall]
  exact (dist_triangle_right _ _ (w.center l)).trans (by linarith)

theorem neighbors_diameter (k : Site) (x : Point 2) (hx : x ∈ tsupport ⇑(w.neighbors k))
    (y : Point 2) (hy : y ∈ tsupport ⇑(w.neighbors k)) : dist x y ≤ 6 * r := by
  have h₁ := Metric.mem_closedBall.mp (w.neighbors_support k hx)
  have h₂ := Metric.mem_closedBall.mp (w.neighbors_support k hy)
  exact (dist_triangle_right _ _ (w.center k)).trans (by linarith)

end Window
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Contact
end
