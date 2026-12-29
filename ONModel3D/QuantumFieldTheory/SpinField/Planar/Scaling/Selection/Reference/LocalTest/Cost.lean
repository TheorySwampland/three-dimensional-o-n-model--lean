module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Entry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Price the finite table before passing its conditional estimate to arbitrary spatial tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

include hk in
theorem lower_cube :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) x,
      Real.exp (-(B*(n+1:ℝ)^3)) ≤ entries q (cubes.box n) x := by
  obtain ⟨B,hB,h⟩ := Meet.Terminal.lower hk
  refine ⟨B,hB,fun n x => ?_⟩
  cases n with
  | zero =>
    refine le_trans ?_ (Reading.empty q x).symm.le
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  | succ n =>
    refine le_trans ?_ (h n x)
    rw [Real.exp_le_exp,neg_le_neg_iff]
    push_cast
    gcongr
    linarith

include hk in
theorem total_price :
    ∃ B : ℝ, ∀ (n : ℕ) (a : (↥(cubes.box n) → A) → ℝ),
      ∑ x, ‖a x‖ ≤ Real.exp (B*(n+1:ℝ)^3) * ‖(Hilbert.tests q).expand (cubes.box n) a‖ := by
  obtain ⟨B,_,hb⟩ := lower_cube (hk := hk)
  refine ⟨2*B,fun n a => ?_⟩
  let S := cubes.box n
  let M := Real.exp (2*B*(n+1:ℝ)^3) * ‖(Hilbert.tests q).expand S a‖
  have he : ∑ x, entries q S x * M = M := by rw [← sum_mul,Reading.total,one_mul]
  refine (sum_le_sum (s := univ) (f := fun x => ‖a x‖) (g := fun x => entries q S x * M)
    (fun x _ => ?_)).trans_eq he
  have hu := hb n x
  have ht := (mul_le_mul_of_nonneg_right hu (abs_nonneg (a x))).trans (Meet.Terminal.entry hk _ a x)
  have hd := mul_le_mul hu ht (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
    ((source hk).positive S x).le
  rw [← mul_assoc,← Real.exp_add,show -(B*(n+1:ℝ)^3) + -(B*(n+1:ℝ)^3) =
      -(2*B*(n+1:ℝ)^3) by ring,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at hd
  rw [Real.norm_eq_abs]
  exact hd.trans_eq (by unfold M S; ring)

theorem table_tail (e : Estimates hk) (i : Site) :
    ∃ B D : ℝ, 0 ≤ D ∧ ∀ᶠ j in atTop, ∀ n : ℕ, n ≤ j →
      ∀ a : (↥(cubes.box n) → A) → ℝ,
      let f := (Hilbert.tests q).expand (cubes.box n) a
      let g := condition q i f
      ‖g - (source hk).localize (cubes.box j) g‖ ≤
        D * (Real.sqrt e.s)^j * (Real.exp (B*(n+1:ℝ)^3) * ‖f‖) := by
  obtain ⟨B,hB⟩ := total_price (hk := hk)
  obtain ⟨D,hD,h⟩ := word_tail e i
  refine ⟨B,D,hD,?_⟩
  filter_upwards [h] with j hj
  intro n hn a f g
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hB n a) (by positivity))
  let L := (ContinuousLinearMap.id ℝ (Hilbert q) - (source hk).localize (cubes.box j)).comp
    (condition q i)
  change ‖L ((Hilbert.tests q).expand (cubes.box n) a)‖ ≤ _
  rw [Tests.expand,map_sum,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [map_smul,norm_smul,mul_comm ‖a x‖]
  exact mul_le_mul_of_nonneg_right (hj _ (cubes.increase hn) x) (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
