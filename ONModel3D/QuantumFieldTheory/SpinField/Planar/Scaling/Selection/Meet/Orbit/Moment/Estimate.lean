module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Moment.Cylinder
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Finite-word time decay, with the input charged at twice the requested moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Moment

open Reference MeasureTheory Finset
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}
    {p : ℕ} {f : Hilbert q}


private theorem transfer {r D : ℝ} (hp : 2 ≤ p) (hr : 0 ≤ r) (hD : 0 ≤ D)
    (hk : K.push q = q) (hf : MemLp f (↑(2*p : ℕ)) q.toMeasure) (t j : ℕ)
    (h : ‖(source hk).slice cubes j (centered hk t f)‖ ≤ (D * r^p) * ‖f‖) :
    lpNorm ((source hk).slice cubes j (centered hk t f)) p q.toMeasure ≤
      ((D + 1)*r) * (4 * lpNorm f (↑(2*p : ℕ)) q.toMeasure) := by
  refine gain hp hk t j hf (by positivity) (h.trans ?_)
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (norm_nonneg _)
  exact (le_add_of_nonneg_right zero_le_one).trans
    (le_self_pow₀ (by linarith : 1 ≤ D + 1) (by omega))

theorem single_word (e : Estimates hk) (t n : ℕ)
    (a : (↥(cubes.box n) → A) → ℝ) (p : ℕ) (hp : 2 ≤ p)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hrp : r^p = e.r) (hsp : s^p = e.s) (m N : ℕ) :
    let f := (Hilbert.tests q).expand (cubes.box n) a
    ∑ j ∈ range N, weight m j *
        lpNorm ((source hk).slice cubes j (centered hk t f)) p q.toMeasure ≤
      (weight (m+1) (cutoff e.H n) + ∑' j, weight (m+1) j * s^j) *
        (((e.C*((n+1:ℝ)) + 1) * r^t) * (4 * lpNorm f (↑(2*p : ℕ)) q.toMeasure)) := by
  intro f
  have hq : MemLp f (↑(2*p : ℕ)) q.toMeasure := by
    unfold f
    rw [memLp_iff,LocalTest.table_moment _ _ _ _ (by omega)]
    exact ENNReal.ofReal_lt_top
  have hc := e.nonneg
  let B := e.C*((n+1:ℝ))
  let M := 4 * lpNorm f (↑(2*p : ℕ)) q.toMeasure
  have hm0 : 0 ≤ M := mul_nonneg (by norm_num) lpNorm_nonneg
  have hB : 0 ≤ B := mul_nonneg hc (by positivity)
  have hm : 0 ≤ ((B+1)*r^t)*M := by positivity
  apply weighted (N := cutoff e.H n) (d := fun j => lpNorm ((source hk).slice cubes j (centered hk t f)) p q.toMeasure) hs (by
    apply lt_of_not_ge
    intro h
    exact e.space_lt.not_ge (hsp ▸ one_le_pow₀ h : 1 ≤ e.s)) hm
  · intro j
    refine transfer hp (pow_nonneg hr.le t) hB hk hq t j ?_
    rw [pow_right_comm, hrp, mul_assoc e.C]
    exact early e.time hc e.time_pos e.time_lt t n a j
  intro j hj
  refine (transfer hp (mul_nonneg (pow_nonneg hs.le j) (pow_nonneg hr.le t))
    (mul_nonneg (by positivity : 0 ≤ (j+1:ℝ)) hB) hk hq t j ?_).trans ?_
  · rw [mul_pow,pow_right_comm s j,pow_right_comm r t,hsp,hrp]
    refine (late e.time e.space hc e.time_pos e.space_pos t n a hj).trans_eq ?_
    unfold B f
    ring
  change ((((j+1:ℝ)*B + 1) * (s^j * r^t)) * M) ≤ _
  have hle : (j+1:ℝ)*B + 1 ≤ ((j+1:ℝ) * (B+1)) := by
    rw [mul_add,mul_one]
    exact add_le_add le_rfl (by simp)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle
    (by positivity : 0 ≤ s^j * r^t)) hm0).trans_eq ?_
  unfold M B
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Moment
end
