module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Absorption
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cubic cutoff absorbs the whole price of the finite table for one conditional projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

theorem tail (e : Estimates hk) (i : Site) :
    ∃ (H : ℕ) (r C : ℝ), 0 < r ∧ r < 1 ∧ 1 ≤ C ∧
      ∀ (n : ℕ) (a : (↥(cubes.box n) → A) → ℝ) (k : ℕ), cutoff H n < k →
        let f := (Hilbert.tests q).expand (cubes.box n) a
        ‖(source hk).slice cubes k (condition q i f)‖ ≤
          ((k+1:ℝ)*r^k) * (C * ‖f‖) := by
  obtain ⟨B,D,hD,he⟩ := table_tail e i
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  let s := Real.sqrt e.s
  have hs : 0 < s := Real.sqrt_pos_of_pos e.space_pos
  have hu : s < 1 := (Real.sqrt_lt_sqrt e.space_pos.le e.space_lt).trans_eq Real.sqrt_one
  let c := -Real.log s
  have hc : 0 < c := neg_pos.mpr (Real.log_neg hs hu)
  obtain ⟨J,hJ⟩ := Meet.Terminal.pays B hc
  let H := max J N
  have hp : Meet.Terminal.Pays B c H := ⟨hJ.1.trans (le_max_left _ _),
    hJ.2.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_left _ _)) (by positivity))⟩
  let r := Real.exp (-c/2)
  let C := max 1 D
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨H,r,C,Real.exp_pos _,Real.exp_lt_one_iff.mpr (by linarith),hC,?_⟩
  intro n a k hk' f
  have hb := hp.before hk'
  have ht : N < k := lt_of_le_of_lt ((le_max_right J N).trans
    (Nat.le_mul_of_pos_right H (by positivity : 0 < (n+1)^3))) hk'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
  rw [add_comm 2 j]
  refine (slice_bound hk (j+1) (condition q i f)).trans ?_
  refine (hN (j+1) (by omega) n (by omega) a).trans ?_
  have ha := hp.exp hc (Nat.zero_le (n+1)) (show cutoff H n < j+2 by omega)
  rw [Nat.cast_zero,sub_zero,neg_mul_eq_neg_mul,Real.exp_mul_natCast,
    show Real.exp (-c) = s by rw [show -c = Real.log s from neg_neg _,Real.exp_log hs]] at ha
  have hx : C ≤ ((j+2:ℕ):ℝ) * C + C := le_add_of_nonneg_left
    (mul_nonneg (by positivity) (zero_le_one.trans hC))
  have hw : D ≤ (((j+2:ℕ):ℝ)+1)*C := by
    rw [add_mul,one_mul]
    exact (le_max_right _ _).trans hx
  have hy := (pow_le_pow_of_le_one hs.le hu.le (Nat.le_succ j))
  have hz := (mul_le_mul_of_nonneg_right hy (Real.exp_pos (B*(n+1:ℝ)^3)).le).trans ha
  calc
    _ = D * (s^(j+1) * Real.exp (B*(n+1:ℝ)^3)) * ‖f‖ := by unfold f s; ring
    _ ≤ ((((j+2:ℕ):ℝ)+1)*C) * r^(j+2) * ‖f‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul hw hz (by positivity) (by positivity)) (norm_nonneg _)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
