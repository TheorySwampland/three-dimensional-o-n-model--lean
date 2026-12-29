module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Word.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Linear
import ONModel3D.StatisticalMechanics.Cylinder
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The insertion at a fixed fine site is a regular test. Its
actual finite fine-box reports tend to it in every finite moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer

open Reference Reading Reading.Orbit MeasureTheory Finset Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} (hk : K.push q = q)

open StatisticalMechanics LocalTest
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box width_pos)
open Reading.Orbit renaming weight → stageWeight

theorem card_bound (i : Site) (r : ℕ) {V : Finset Site} (hv : V ⊆ move i (box r)) :
    (V.card : ℝ) ≤ 8 * stageWeight 3 r := by
  refine (Nat.cast_le.mpr (card_le_card hv)).trans ?_
  unfold StatisticalMechanics.move
  rw [card_map,PhaseDiagram.Pressure.box_card,Orbit.weight]
  push_cast
  refine (pow_le_pow_left₀ (by positivity)
    (show 2*(r:ℝ)+1 ≤ 2*(r+1) by linarith) 3).trans_eq ?_
  rw [mul_pow]
  norm_num

theorem local_contribution {i : Site} {R : ℕ} (hi : i ∈ box R)
    (h : regular hk) (r : ℕ) :
    (source hk).localize (cubes.box (R+2*r+1))
      (contribution hk (move i (box r)) r h) = contribution hk (move i (box r)) r h := by
  unfold contribution
  rw [map_sum]
  refine sum_congr rfl fun u hu => atom_local hk r u h.val ?_
  intro x hx
  rw [Critical.mem_box_norm] at hi ⊢
  rw [mem_move_box] at hx hu
  have he := norm_add_le (x-u) u
  have he' := norm_add_le (u-i) i
  rw [sub_add_cancel] at he he'
  push_cast
  linarith only [he,he',hi,hx,hu]

variable (hh : Homogeneous q)

include hh in
theorem contribution_bound (i : Site) (h : regular hk) (p : ℕ) (hp : 2 ≤ p)
    (r : ℕ) {V : Finset Site} (hv : V ⊆ move i (box r)) :
    MemLp (contribution hk V r h) p q.toMeasure ∧
    lpNorm (contribution hk V r h) p q.toMeasure ≤
      8 * (stageWeight 3 r * lpNorm ((source hk).slice cubes r h.val) p q.toMeasure) := by
  refine ⟨(contribution_regular hk V r h).2 p,?_⟩
  refine (finite_lp V (fun u => atom hk r u h.val) (show 1 ≤ p by omega)
    (fun u _ => atom_moment hk r u h.val p)).trans ?_
  simp only [atom_norm hk hh,sum_const,nsmul_eq_mul]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (card_bound i r hv) lpNorm_nonneg

include hh in
theorem contribution_summable (i : Site) (h : regular hk) (p : ℕ) (hp : 2 ≤ p) :
    Summable (fun r => lpNorm (contribution hk (move i (box r)) r h) p q.toMeasure) :=
  Summable.of_nonneg_of_le (fun _ => lpNorm_nonneg)
    (fun r => (contribution_bound hk hh i h p hp r le_rfl).2)
    ((Moment.series hk h 3 p hp).mul_left 8)

include hh in
theorem norm_summable (i : Site) (h : regular hk) :
    Summable (fun r => ‖contribution hk (move i (box r)) r h‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun r => Moment.two_le (le_refl 2) ((contribution_regular hk _ r h).2 2))
    (contribution_summable hk hh i h 2 le_rfl)

include hh in
theorem weighted_summable (i : Site) (h : regular hk) (k R : ℕ) :
    Summable (fun r =>
      stageWeight k (R+2*r+1) * ‖contribution hk (move i (box r)) r h‖) := by
  refine Summable.of_nonneg_of_le (fun _ =>
    mul_nonneg (zero_le_one.trans (weight_one ..)) (norm_nonneg _)) ?_
    ((Moment.series hk h (k+3) 2 le_rfl).mul_left ((R+2:ℝ)^k * 8))
  intro r
  have hu : stageWeight k (R+2*r+1) ≤ (R+2:ℝ)^k * stageWeight k r := by
    unfold stageWeight
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    push_cast
    nlinarith only [Nat.cast_nonneg (α := ℝ) R, Nat.cast_nonneg (α := ℝ) r]
  have hb := contribution_bound hk hh i h 2 le_rfl r le_rfl
  refine (mul_le_mul hu ((Moment.two_le le_rfl hb.1).trans hb.2) (norm_nonneg _)
    (mul_nonneg (by positivity) (zero_le_one.trans (weight_one ..)))).trans_eq ?_
  unfold stageWeight
  rw [pow_add]
  ring

def touch (hh : Homogeneous q) (i : Site) (h : regular hk) : regular hk :=
  ⟨∑' r, contribution hk (move i (box r)) r h,by
    have hs := norm_summable hk hh i h
    refine ⟨?_,fun p => ?_⟩
    · obtain ⟨R,hR⟩ := (eventually_subset_box ({i} : Finset Site)).exists
      exact rapid_series hk (local_contribution hk (hR (mem_singleton_self i)) h)
        hs (fun k => weighted_summable hk hh i h k R)
    rcases le_total p 2 with hp | hp
    · exact (Lp.memLp _).mono_exponent (by exact_mod_cast hp)
    exact (series_lp (by omega : 1 ≤ p) hs.of_norm
      (fun r => (contribution_regular hk _ r h).2 p)
      (contribution_summable hk hh i h p hp)).1⟩

theorem touch_zero (i : Site) : touch hk hh i 0 = 0 := by
  apply Subtype.ext
  simp only [touch,contribution_zero,tsum_zero,Submodule.coe_zero]

theorem split_tendsto (i : Site) (h : regular hk) (p : ℕ) (hp : 2 ≤ p) :
    Tendsto (fun n => lpNorm (split hk n i h - touch hk hh i h).val p q.toMeasure)
      atTop (𝓝 0) := by
  let G := fun n r => contribution hk (box (combine n m) ∩ move i (box r)) r h
  refine diagonal (G := G) (show 1 ≤ p by omega) (norm_summable hk hh i h).of_norm
    ((Moment.series hk h 3 p hp).mul_left 8)
    (fun r => contribution_bound hk hh i h p hp r le_rfl)
    (fun _ r => contribution_bound hk hh i h p hp r inter_subset_right) ?_
  intro r
  have ht : Tendsto (fun n => combine n m) atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.le_mul_of_pos_right n (width_pos m)).trans
      (Nat.le_add_right _ _)) tendsto_id
  filter_upwards [ht.eventually (eventually_subset_box (move i (box r)))] with n hn
  unfold G
  rw [inter_eq_right.mpr hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer
end
