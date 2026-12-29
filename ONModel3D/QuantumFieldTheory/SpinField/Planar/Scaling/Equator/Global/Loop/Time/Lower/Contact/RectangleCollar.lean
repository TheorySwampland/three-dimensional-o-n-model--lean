module

public import UniqueCFT.Entropy.SweepSample
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Complex.Basic

/-! Finite rectangular collars between a compact window and an open enlargement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact

open Set Metric UniqueCFT.Entropy.Sweep

/-- The open axis-aligned square of coordinate radius r. -/
def openSquare (z : ℂ) (r : ℝ) : Set ℂ := {w | |w.re-z.re| < r ∧ |w.im-z.im| < r}

/-- A finite union of open squares with a common coordinate radius. -/
def squareUnion (S : Finset ℂ) (r : ℝ) : Set ℂ := ⋃ z ∈ S, openSquare z r

theorem openSquare_open (z : ℂ) (r : ℝ) : IsOpen (openSquare z r) :=
  (isOpen_lt (Complex.continuous_re.sub continuous_const).abs continuous_const).inter
    (isOpen_lt (Complex.continuous_im.sub continuous_const).abs continuous_const)

theorem squareUnion_open (S : Finset ℂ) (r : ℝ) : IsOpen (squareUnion S r) :=
  isOpen_iUnion fun z => isOpen_iUnion fun _ => openSquare_open z r

private theorem closure_openSquare (z : ℂ) (r : ℝ) :
    closure (openSquare z r) ⊆ {w | |w.re-z.re| ≤ r ∧ |w.im-z.im| ≤ r} := by
  refine closure_minimal (fun _ h => ⟨h.1.le,h.2.le⟩) ?_
  exact (isClosed_le (Complex.continuous_re.sub continuous_const).abs continuous_const).inter
    (isClosed_le (Complex.continuous_im.sub continuous_const).abs continuous_const)

private theorem closure_openSquare_ball (z : ℂ) (r : ℝ) :
    closure (openSquare z r) ⊆ closedBall z (2*r) := by
  intro w hw
  have hw' := closure_openSquare z r hw
  rw [mem_closedBall,dist_eq_norm]
  exact (Complex.norm_le_abs_re_add_abs_im (w-z)).trans (by
    rw [Complex.sub_re,Complex.sub_im,two_mul]
    exact add_le_add hw'.1 hw'.2)

private theorem squareUnion_compact (S : Finset ℂ) (r : ℝ) : IsCompact (closure (squareUnion S r)) := by
  have hK : IsCompact (⋃ z ∈ S, closedBall z (2*r)) := S.finite_toSet.isCompact_biUnion
    (fun _ _ => isCompact_closedBall _ _)
  refine hK.of_isClosed_subset isClosed_closure ?_
  unfold squareUnion
  rw [S.closure_biUnion]
  exact iUnion₂_mono fun z _ => closure_openSquare_ball z r

theorem squareUnion_window (S : Finset ℂ) (r : ℝ) : Window (squareUnion S r) :=
  ⟨(squareUnion_open S r).measurableSet,(squareUnion_compact S r).isBounded.subset subset_closure⟩

/-- The two intermediate collars use the same centers. Doubling the
coordinate radius gives room around the closure of every inner square. -/
theorem rectangular_collar {K X : Set ℂ} (hK : IsCompact K) (hX : IsOpen X) (hKX : K ⊆ X) :
    ∃ (S : Finset ℂ) (r : ℝ), 0 < r ∧ K ⊆ squareUnion S r ∧
      closure (squareUnion S r) ⊆ squareUnion S (2*r) ∧ closure (squareUnion S (2*r)) ⊆ X := by
  classical
  obtain ⟨d,hd,hKX'⟩ := hK.exists_cthickening_subset_open hX hKX
  let r := d/4
  have hr : 0 < r := by positivity
  have h := hK.elim_finite_subcover_image (c := fun z => openSquare z r)
    (fun z _ => openSquare_open z r) (show K ⊆ ⋃ z ∈ K, openSquare z r from fun z hz =>
      mem_iUnion₂.mpr ⟨z,hz,by simp [openSquare,hr]⟩)
  obtain ⟨S,hS,hs,hcover⟩ := h
  refine ⟨hs.toFinset,r,hr,?_,?_,?_⟩
  · intro a ha
    obtain ⟨z,hz,haz⟩ := mem_iUnion₂.mp (hcover ha)
    exact mem_iUnion₂.mpr ⟨z,hs.mem_toFinset.mpr hz,haz⟩
  · unfold squareUnion
    rw [Finset.closure_biUnion]
    refine iUnion₂_mono fun z _ => (closure_openSquare z r).trans ?_
    exact fun _ hz => ⟨hz.1.trans_lt (by linarith only [hr]),hz.2.trans_lt (by linarith only [hr])⟩
  unfold squareUnion
  rw [Finset.closure_biUnion]
  refine iUnion₂_subset fun z hz w hw => ?_
  have hzK := hS (hs.mem_toFinset.mp hz)
  have hdist := mem_closedBall.mp (closure_openSquare_ball z (2*r) hw)
  exact hKX' (mem_cthickening_of_dist_le w z d K hzK (hdist.trans (show 2*(2*r) ≤ d by unfold r; linarith)))

/-- Two separated outer windows can be fitted with their rectangular
collars independently. The outer unions retain the same separation. -/
theorem separated_rectangular_collars {A B X Y : Set ℂ} (hA : Window A) (hB : Window B)
    (hX : IsOpen X) (hY : IsOpen Y) (hi : closure A ⊆ X) (hj : closure B ⊆ Y)
    (hd : Disjoint (closure X) (closure Y)) :
    ∃ (S T : Finset ℂ) (r q : ℝ), 0 < r ∧ 0 < q ∧
      closure A ⊆ squareUnion S r ∧ closure B ⊆ squareUnion T q ∧
      closure (squareUnion S r) ⊆ squareUnion S (2*r) ∧
      closure (squareUnion T q) ⊆ squareUnion T (2*q) ∧
      closure (squareUnion S (2*r)) ⊆ X ∧ closure (squareUnion T (2*q)) ⊆ Y ∧
      Disjoint (closure (squareUnion S (2*r))) (closure (squareUnion T (2*q))) := by
  obtain ⟨S,r,hr,ha,hS,hSX⟩ := rectangular_collar hA.bounded.isCompact_closure hX hi
  obtain ⟨T,q,hq,hb,hT,hTY⟩ := rectangular_collar hB.bounded.isCompact_closure hY hj
  exact ⟨S,T,r,q,hr,hq,ha,hb,hS,hT,hSX,hTY,hd.mono (hSX.trans subset_closure) (hTY.trans subset_closure)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact
end
