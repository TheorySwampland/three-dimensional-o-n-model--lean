module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Table
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Local.Control

open Reference Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Moment
open MeasureTheory Filter Finset
open LocalTest (regular regular_moment)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}

open Packet

/-- Detect failure of a single bound on one absolutely summable
sequence. Both indices of the controlling norm increase together. -/
theorem of_absolute {f : regular hk → ℝ}
    (hs : ∀ (c : ℝ) (x), f (c • x) = ‖c‖ * f x)
    (h : ∀ x : ℕ → regular hk, Absolute x → ∃ C : ℝ, ∀ n, f (x n) ≤ C) :
    Bound f := by
  by_contra hn
  have hw (n : ℕ) : ∃ x : regular hk,
      size hk n (n+2) x.val ≤ (1/2:ℝ)^n ∧ f x = (n:ℝ)+1 := by
    let r := (1/2:ℝ)^n
    have hr : 0 < r := by unfold r; positivity
    have hv : ∃ v : regular hk, ((n:ℝ)+1)/r * size hk n (n+2) v.val < f v := by
      by_contra! hno
      exact hn ⟨n,n+2,by omega,_,div_nonneg (by positivity) hr.le,hno⟩
    obtain ⟨v,hv⟩ := hv
    have hp := lt_of_le_of_lt (mul_nonneg
      (div_nonneg (by positivity) hr.le) (size_nonneg ..)) hv
    refine ⟨(((n:ℝ)+1)/f v) • v,?_,?_⟩
    · change _ ≤ r
      rw [size_smul,Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,
        div_le_iff₀ hp,mul_comm r]
      rw [div_mul_eq_mul_div,div_lt_iff₀ hr] at hv
      exact hv.le
    rw [hs,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hp.ne']
  choose x hx hfx using hw
  have ha : Absolute x := by
    intro k p hp
    apply (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)).of_norm_bounded_eventually_nat
    filter_upwards [eventually_ge_atTop k,eventually_ge_atTop p] with n hk' hp'
    rw [Real.norm_of_nonneg (size_nonneg ..)]
    exact (size_mono hp (by omega : p ≤ n+2) hk' (x n)).trans (hx n)
  obtain ⟨C,hC⟩ := h x ha
  obtain ⟨n,hn⟩ := exists_nat_gt C
  exact hn.not_ge ((le_add_of_nonneg_right zero_le_one).trans ((hfx n).symm.trans_le (hC n)))

variable {x : ℕ → regular hk} (h : Absolute x)

/-- Test every bounded sequence of real coefficients on this one
absolutely summable family. -/
abbrev Scalars := BoundedContinuousFunction ℕ ℝ

include h in
theorem absolute_weighted (c : Scalars) : Absolute (fun n => c n • x n) := by
  intro k p hp
  refine Summable.of_nonneg_of_le (fun n => size_nonneg ..) ?_ ((h k p hp).mul_left ‖c‖)
  intro n
  rw [size_smul]
  exact mul_le_mul_of_nonneg_right (c.norm_coe_le_norm n) (size_nonneg ..)

def combine : Scalars →ₗ[ℝ] regular hk where
  toFun c := (absolute_weighted h c).total
  map_add' c d := by
    apply Subtype.ext
    rw [Submodule.coe_add,← (absolute_weighted h (c+d)).sum.tsum_eq,
      ← (absolute_weighted h c).sum.tsum_eq,← (absolute_weighted h d).sum.tsum_eq,
      ← (absolute_weighted h c).summable.tsum_add (absolute_weighted h d).summable]
    exact tsum_congr fun n => congrArg Subtype.val (add_smul (c n) (d n) (x n))
  map_smul' a c := by
    apply Subtype.ext
    change _ = a • (absolute_weighted h c).total.val
    rw [← (absolute_weighted h (a • c)).sum.tsum_eq,
      ← (absolute_weighted h c).sum.tsum_eq,← (absolute_weighted h c).summable.tsum_const_smul]
    exact tsum_congr fun n => congrArg Subtype.val (smul_assoc a (c n) (x n))

theorem combine_le (k p : ℕ) (hp : 2 ≤ p) (c : Scalars) :
    size hk k p (combine h c).val ≤ (∑' n, size hk k p (x n).val) * ‖c‖ := by
  apply ((absolute_weighted h c).size_le k p hp).trans
  rw [mul_comm,← tsum_mul_left]
  refine ((absolute_weighted h c) k p hp).tsum_le_tsum ?_ ((h k p hp).mul_left ‖c‖)
  intro n
  rw [size_smul]
  exact mul_le_mul_of_nonneg_right (c.norm_coe_le_norm n) (size_nonneg ..)

def point (n : ℕ) : Scalars :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun i => if i = n then (1:ℝ) else 0) 1 (fun i => by split <;> simp)

theorem point_norm (n : ℕ) : ‖point n‖ ≤ 1 := by
  apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
  intro i
  change ‖if i = n then (1:ℝ) else 0‖ ≤ 1
  split <;> simp

theorem combine_point (n : ℕ) : combine h (point n) = x n := by
  apply Subtype.ext
  change (absolute_weighted h (point n)).total.val = _
  rw [← (absolute_weighted h (point n)).sum.tsum_eq,tsum_eq_single n]
  · have he : point n n = 1 := ite_eq_left rfl
    rw [he,one_smul]
  intro i hi
  have he : point n i = 0 := ite_eq_right hi
  simp [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Local.Control
end
