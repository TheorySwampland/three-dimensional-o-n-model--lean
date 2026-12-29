module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Rim
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! An explicit correction of the full interaction sum has rapidly
summable cost in every moment. Its conditional differences on the
inner half are the exact infinite-volume derivatives. -/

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
open Reading.Orbit.Insertion (Moderate Close moment moment_zero)

include hh in
theorem extension_total (h : regular hk) (p : ℕ) (hp : 2 ≤ p) (d : ℕ) :
    Summable (fun x : ℕ × ℕ =>
      stageWeight d x.2 * moment p (extension hk h x.2 x.1)) := by
  have hz (r D : ℕ) (hd : D ∉ range (2*r)) :
      stageWeight d D * moment p (extension hk h D r) = 0 := by
    rw [extension_zero hk h (le_of_not_gt (mt mem_range.mpr hd)),moment_zero,mul_zero]
  have ha (r D : ℕ) : 0 ≤ stageWeight d D * moment p (extension hk h D r) :=
    mul_nonneg (zero_le_one.trans (weight_one ..)) lpNorm_nonneg
  refine (summable_prod_of_nonneg fun x => ha x.1 x.2).mpr
    ⟨fun r => summable_of_ne_finset_zero (hz r),?_⟩
  refine Summable.of_nonneg_of_le (fun r => tsum_nonneg (ha r)) ?_
    ((Moment.total hk (d+1+3) p hp h).summable.mul_left (2 * 2^d * 64))
  intro r
  rw [tsum_eq_sum (hz r)]
  let c := 2^d * stageWeight d r * (64 * Moment.price hk 3 p h.val r)
  have hc : 0 ≤ c := mul_nonneg
    (mul_nonneg (by positivity) (zero_le_one.trans (weight_one ..)))
    (mul_nonneg (by norm_num) (Moment.price_nonneg ..))
  refine (sum_le_card_nsmul _ _ c (fun D hd => ?_)).trans ?_
  · have hu : stageWeight d D ≤ 2^d * stageWeight d r := by
      have he : (D:ℝ) < 2*(r:ℝ) := by exact_mod_cast mem_range.mp hd
      unfold stageWeight
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    exact mul_le_mul hu (extension_bound hk hh h D r p hp) lpNorm_nonneg
      (mul_nonneg (by positivity) (zero_le_one.trans (weight_one ..)))
  rw [card_range,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right
    (show ((2*r:ℕ):ℝ) ≤ 2*((r:ℝ)+1) by push_cast; linarith) hc).trans_eq ?_
  unfold c Moment.price stageWeight
  rw [pow_add,pow_succ]
  ring

theorem correction_small (h : regular hk) : Insertion.Small (correction hk hh h) := by
  intro p hp d
  refine Summable.of_nonneg_of_le (fun _ =>
    mul_nonneg (zero_le_one.trans (weight_one ..)) lpNorm_nonneg) (fun D => ?_)
    (extension_total hk hh h p hp d).prod_symm.prod
  change _ ≤ ∑' r, stageWeight d D * moment p (extension hk h D r)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (correction_bound hk hh h D p hp)
    (zero_le_one.trans (weight_one ..))

def region (h : regular hk) (D : ℕ) := ∑ u ∈ box D, shiftMap hk hh u h

theorem region_sum (h : regular hk) (D : ℕ) :
    HasSum (fun r => contribution hk (box D) r h) (region hk hh h D).val := by
  simp only [region,Submodule.coe_sum,shiftMap_apply]
  exact hasSum_sum fun u _ => atom_hasSum hk hh u h

theorem region_moderate (h : regular hk) : Moderate (region hk hh h) := by
  intro p hp
  refine ⟨3,8 * moment p h,mul_nonneg (by norm_num) lpNorm_nonneg,?_⟩
  refine .of_forall fun D => ?_
  have hv : box D ⊆ move 0 (box D) := by
    intro u hu
    simpa only [zero_add] using (mem_move (Λ := box D) 0 u).mpr hu
  unfold moment region
  rw [Submodule.coe_sum]
  refine (finite_lp (box D) (fun u => (shiftMap hk hh u h).val)
    (show 1 ≤ p by omega) (fun u _ => regular_moment _ p)).trans ?_
  simp only [shiftMap_apply,translate_norm,sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (card_bound 0 D hv) lpNorm_nonneg).trans_eq
    (mul_right_comm _ _ _)

def adjusted (h : regular hk) := region hk hh h + correction hk hh h

theorem adjusted_close (h : regular hk) : Close (adjusted hk hh h) (region hk hh h) := by
  rw [Close,adjusted,add_sub_cancel_left]
  exact correction_small hk hh h

theorem adjusted_moderate (h : regular hk) : Moderate (adjusted hk hh h) :=
  (adjusted_close hk hh h).moderate (region_moderate hk hh h)

theorem adjusted_sum (h : regular hk) (D : ℕ) :
    HasSum (fun r => contribution hk (box D ∪ rim D r) r h) (adjusted hk hh h D).val := by
  have he := (region_sum hk hh h D).add (extension_norm hk hh h D).of_norm.hasSum
  refine he.congr_fun fun r => ?_
  exact sum_union disjoint_sdiff_self_right

theorem adjusted_inside (e : Estimates hk) (h : regular hk) {D : ℕ} {i : Site}
    (hi : i ∈ box (D/2)) :
    difference q i (adjusted hk hh h D).val = (gradient hh e i h).val := by
  refine ((difference q i).hasSum (adjusted_sum hk hh h D)).unique ?_
  change HasSum _ (difference q i (∑' r, contribution hk (move i (box r)) r h))
  refine ((difference q i).hasSum (norm_summable hk hh i h).of_norm.hasSum).congr_fun
    fun r => ?_
  simp only [contribution,map_sum]
  exact (sum_subset (rim_cover hi r) (fun _ _ hu => difference_outside hk r h.val hu)).symm

theorem adjusted_fixed (e : Estimates hk) {h : regular hk} (hz : gradient hh e 0 h = 0)
    {D : ℕ} {i : Site} (hi : i ∈ box (D/2)) :
    condition q i (adjusted hk hh h D).val = (adjusted hk hh h D).val := by
  apply Eq.symm
  apply sub_eq_zero.mp
  exact (adjusted_inside hk hh e h hi).trans (congrArg Subtype.val (gradient_all hk hh e hz i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer
end
