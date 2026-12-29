module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Cut
import Mathlib.Tactic.Ring

/-! Use the actual fine radius and diagonal truncation of each
coarse report. Zero derivative makes this truncated perturbation
rapidly close to a single sequence of finite outer words. -/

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
open Reading.Orbit.Insertion (Moderate Close Supported moment moment_nonneg crop)
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width_pos)

theorem collected (n : ℕ) (h : regular hk) (hn : 0 < n) :
    potential hk n h = region hk hh (crop hk (n-1) h) (combine n m) := by
  apply Subtype.ext
  simp only [potential,region,contribution,Submodule.coe_sum,shiftMap_apply,
    ← translate_atom hk hh]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← map_sum,Sample.sum_slice]
  have he : cubes.box n = box (n-1) := by
    cases n with
    | zero => omega
    | succ n => rfl
  rw [he]
  rfl

theorem fine_mono (m : ℕ) : StrictMono (fun n => combine n m) :=
  fun _ _ h => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right h (width_pos m)) m

theorem close_fine {X Y : ℕ → regular hk} (h : Close X Y) :
    Close (fun n => X (combine n m)) (fun n => Y (combine n m)) := by
  intro p hp k
  refine Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (zero_le_one.trans (weight_one ..)) (moment_nonneg ..))
    (fun n => ?_) ((h p hp k).comp_injective (fine_mono m).injective)
  have hn : n ≤ combine n m :=
    (Nat.le_mul_of_pos_right n (width_pos m)).trans (Nat.le_add_right _ _)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (add_le_add (Nat.cast_le.mpr hn) (le_refl (1:ℝ))) k) (moment_nonneg ..)

theorem fine_weight (m n : ℕ) :
    stageWeight 3 (combine n m) ≤ ((width m:ℝ)+m+1)^3 * stageWeight 3 n := by
  have hn : combine n m ≤ (width m + m) * (n+1) := by
    rw [combine,add_mul,mul_add,mul_one,mul_comm (width m) n]
    exact Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  simpa only [Nat.cast_add] using Insertion.compare_weight 3 hn

theorem region_bound (h : regular hk) (D p : ℕ) (hp : 2 ≤ p) :
    moment p (region hk hh h D) ≤ 8 * stageWeight 3 D * moment p h := by
  have hv : box D ⊆ move 0 (box D) := by
    intro u hu
    simpa only [zero_add] using (mem_move (Λ := box D) 0 u).mpr hu
  unfold moment region
  rw [Submodule.coe_sum]
  refine (finite_lp (box D) (fun u => (shiftMap hk hh u h).val)
    (show 1 ≤ p by omega) (fun _ _ => regular_moment _ p)).trans ?_
  simp only [shiftMap_apply,translate_norm,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_bound 0 D hv) lpNorm_nonneg

include hh in
theorem potential_moderate (h : regular hk) :
    Moderate (fun n => potential hk n h) := by
  refine Insertion.sumAt_moderate hk hh h (r := id)
    (V := fun n => box (combine n m)) (.of_forall fun n u hu => ?_)
  exact Critical.mem_box_norm.mpr ((Critical.mem_box_norm.mp hu).trans
    (Nat.cast_le.mpr ((fine_mono m).monotone (Nat.le_succ n))))

theorem potential_close (h : regular hk) :
    Close (fun n => potential hk n h) (fun n => region hk hh h (combine n m)) := by
  have hc := Insertion.crop_close hk h (D := 1) (r := fun n => n-1)
    (.of_forall fun n => by omega)
  intro p hp d
  let c := (8:ℝ) * ((width m:ℝ)+m+1)^3
  refine ((hc p hp (d+3)).mul_left c).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  let g := crop hk (n-1) h - h
  have he : potential hk n h - region hk hh h (combine n m) =
      region hk hh g (combine n m) := by
    rw [collected hk hh n h hn]
    simp only [g,region,map_sub,sum_sub_distrib]
  simp only [Pi.sub_apply,he]
  rw [Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans (weight_one ..)) (moment_nonneg ..))]
  refine (mul_le_mul_of_nonneg_left (region_bound hk hh g _ p hp)
    (zero_le_one.trans (weight_one ..))).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (fine_weight m n) (by norm_num : (0:ℝ) ≤ 8))
      (moment_nonneg p g)) (zero_le_one.trans (weight_one d n))).trans_eq ?_
  unfold stageWeight c g
  rw [pow_add]
  ring

theorem outer_potential (e : Estimates hk) {h : regular hk} (hz : gradient hh e 0 h = 0) :
    ∃ (Y : ℕ → regular hk) (N : ℕ → ℕ), Moderate Y ∧
      Close (fun n => potential hk n h) Y ∧
      ∀ n, Supported (box (N n) \ box (combine n m / 2)) (Y n) := by
  obtain ⟨Y,N,_,hc,hs⟩ := outer hk hh e hz
  have ha := (potential_close hk hh h).trans (close_fine hk hc)
  exact ⟨fun n => Y (combine n m),fun n => N (combine n m),
    ha.symm.moderate (potential_moderate hk hh h),ha,fun n => hs _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer
end
