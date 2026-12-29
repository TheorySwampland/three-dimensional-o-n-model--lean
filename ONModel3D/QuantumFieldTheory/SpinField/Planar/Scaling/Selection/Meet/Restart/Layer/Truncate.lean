module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Outer
import ONModel3D.StatisticalMechanics.Cylinder
import Mathlib.Tactic.Ring

/-! At a fixed fine site the diagonal truncation converges with
all polynomial weights. Each missed translate pays for the current
volume radius through its own support radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer

open Reference Reading Reading.Orbit MeasureTheory Finset Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} (hk : K.push q = q)
    (hh : Homogeneous q)

open StatisticalMechanics LocalTest
open Reading.Orbit renaming weight → stageWeight
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box width_pos)
open Recovery.Layer.Band.Tree (combine)
open Reading.Orbit.Insertion (Close moment compare_weight small_of_bounds)

def missed (m : ℕ) (i : Site) (n r : ℕ) :=
  move i (box r) \ (if r < n+1 then box (combine n m) else ∅)

theorem missed_large {R n r : ℕ} {i u : Site} (hi : i ∈ box R)
    (hu : u ∈ missed m i n r) : n ≤ (R+1)*(r+1) := by
  have hn : n ≤ combine n m :=
    (Nat.le_mul_of_pos_right n (width_pos m)).trans (Nat.le_add_right _ _)
  obtain ⟨hv,hw⟩ := mem_sdiff.mp hu
  have hr : n < R+r := by
    by_contra! h
    apply hw
    rw [ite_eq_left (by omega : r < n+1),Critical.mem_box_norm]
    have he := norm_add_le (u-i) i
    rw [sub_add_cancel] at he
    refine (he.trans (add_le_add ((mem_move_box ..).mp hv)
      (Critical.mem_box_norm.mp hi))).trans ?_
    exact_mod_cast (by omega : r+R ≤ combine n m)
  rw [add_mul,mul_add,one_mul]
  omega

theorem missed_sum (i : Site) (h : regular hk) (n : ℕ) :
    HasSum (fun r => contribution hk (missed m i n r) r h)
      (touch hk hh i h - split hk n i h).val := by
  let G (r : ℕ) := contribution hk (box (combine n m) ∩ move i (box r)) r h
  let F (r : ℕ) := if r < n+1 then G r else 0
  have hs : HasSum F (split hk n i h).val := by
    have ht : HasSum F (∑ r ∈ range (n+1), F r) :=
      hasSum_sum_of_ne_finset_zero (fun r hr => ite_eq_right (mt mem_range.mpr hr))
    have he : (∑ r ∈ range (n+1), F r) = (split hk n i h).val :=
      sum_congr rfl fun _ hr => ite_eq_left (mem_range.mp hr)
    rw [← he]
    exact ht
  refine ((norm_summable hk hh i h).of_norm.hasSum.sub hs).congr_fun fun r => ?_
  unfold F G missed
  split
  · unfold contribution
    rw [inter_comm,← sum_inter_add_sum_sdiff (move i (box r)) (box (combine n m)),
      add_sub_cancel_left]
  rw [sdiff_empty,sub_zero]

include hh in
theorem missed_price {R : ℕ} {i : Site} (hi : i ∈ box R) (h : regular hk)
    (n r p k : ℕ) (hp : 2 ≤ p) :
    stageWeight k n * lpNorm (contribution hk (missed m i n r) r h) p q.toMeasure ≤
      (((R+1:ℕ):ℝ)+1)^k * 8 * Moment.price hk (k+3) p h.val r := by
  rcases (missed m i n r).eq_empty_or_nonempty with hv | hv
  · rw [hv,contribution,sum_empty,← toReal_eLpNorm,eLpNorm_congr_ae
      (Lp.coeFn_zero ℝ 2 q.toMeasure),eLpNorm_zero,ENNReal.toReal_zero,mul_zero]
    exact mul_nonneg (by positivity) (Moment.price_nonneg ..)
  have hu := compare_weight k (missed_large hi hv.choose_spec)
  have hb := (contribution_bound hk hh i h p hp r
    (show missed m i n r ⊆ move i (box r) from sdiff_subset)).2
  refine (mul_le_mul hu hb lpNorm_nonneg
    (mul_nonneg (by positivity) (zero_le_one.trans (weight_one ..)))).trans_eq ?_
  unfold Moment.price stageWeight
  rw [pow_add]
  ring

theorem split_close (i : Site) (h : regular hk) :
    Close (fun n => split hk n i h) (fun _ => touch hk hh i h) := by
  obtain ⟨R,hR⟩ := (eventually_subset_box ({i} : Finset Site)).exists
  have hi := hR (mem_singleton_self i)
  apply Insertion.Close.symm
  refine small_of_bounds fun p hp k =>
    ⟨(((R+1:ℕ):ℝ)+1)^k * 8 * Moment.size hk (k+3) p h.val,?_⟩
  refine .of_forall fun n => ?_
  let F := fun r => contribution hk (missed m i n r) r h
  have hs := missed_sum hk hh i h n
  have he (r) := contribution_bound hk hh i h p hp r
    (show missed m i n r ⊆ move i (box r) from sdiff_subset)
  have ha : Summable (fun r => lpNorm (F r) p q.toMeasure) :=
    Summable.of_nonneg_of_le (fun _ => lpNorm_nonneg) (fun r => (he r).2)
      ((Moment.series hk h 3 p hp).mul_left 8)
  have hl := (series_lp (by omega : 1 ≤ p) hs.summable (fun r => (he r).1) ha).2
  rw [hs.tsum_eq] at hl
  refine (mul_le_mul_of_nonneg_left hl (zero_le_one.trans (weight_one k n))).trans ?_
  rw [Moment.size,← tsum_mul_left,← tsum_mul_left]
  exact (ha.mul_left _).tsum_le_tsum (fun r => missed_price hk hh hi h n r p k hp)
    ((Moment.total hk (k+3) p hp h).summable.mul_left _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer
end
