module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Space
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative geometric tail for the actual posterior of any fixed finite table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

theorem posterior_tail (e : Estimates hk) (S : Finset Site) (a : (↥S → A) → ℝ) :
    let Q := source hk
    let g := step hk ((Hilbert.tests q).expand S a)
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop, ∀ N : ℕ, n ≤ N →
      ‖Q.localize (cubes.box N) g - Q.localize (cubes.box n) g‖ ≤ D * e.s^n := by
  intro Q g
  obtain ⟨j,hj⟩ := cubes.cover S
  let f := (Hilbert.tests q).expand S a
  have hb (k : ℕ) (hk' : cutoff e.H j < k) :
      ‖Q.slice cubes k g‖ ≤ e.C * ((k+1:ℝ)*(e.s^2)^k) * ‖f‖ := by
    have he := e.space 1 j (a ∘ project hj) k hk'
    rw [pow_one,← Tests.expand_refine] at he
    exact he
  let C := e.C * ‖f‖
  let M := ∑' k, stageWeight 1 k * e.s^k
  have hc : 0 ≤ C := mul_nonneg e.nonneg (norm_nonneg _)
  refine ⟨M * C,mul_nonneg (sum_nonneg e.space_pos _) hc,?_⟩
  filter_upwards [eventually_ge_atTop (cutoff e.H j)] with n hn
  intro N hN
  let d := g - Q.localize (cubes.box n) g
  have hs : 0 ≤ e.s := e.space_pos.le
  have ht : Q.localize (cubes.box N) d =
      Q.localize (cubes.box N) g - Q.localize (cubes.box n) g := by
    rw [show d = _ from rfl,map_sub,Sample.localize_large _ (cubes.increase hN)]
  rw [← ht,← Sample.sum_slice]
  have hz : ∑ k ∈ range (N+1), stageWeight 1 k * e.s^k ≤ M :=
    (weight_sum 1 e.space_pos e.space_lt).sum_le_tsum _ fun k _ =>
      mul_nonneg (zero_le_one.trans (weight_one 1 k)) (pow_nonneg hs k)
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hz hc) (pow_nonneg hs n)))
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [show d = _ from rfl,Sample.slice_residual]
  by_cases hu : k ≤ n
  · rw [ite_eq_left hu,norm_zero]
    exact mul_nonneg (mul_nonneg
      (mul_nonneg (zero_le_one.trans (weight_one 1 k)) (pow_nonneg hs k)) hc) (pow_nonneg hs n)
  have ha := lt_of_not_ge hu
  rw [ite_eq_right hu]
  refine (hb k (hn.trans_lt ha)).trans ?_
  rw [pow_right_comm,sq,stageWeight,pow_one]
  have hd := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs e.space_lt.le ha.le)
    (show 0 ≤ (k+1:ℝ) * e.s^k * C by positivity)
  refine le_trans ?_ hd
  unfold C
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
