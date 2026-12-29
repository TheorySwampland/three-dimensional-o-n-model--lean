module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Moment.Estimate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Pass from one-word weighted estimates to polynomial norms with uniform constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Moment

open Reference MeasureTheory Finset
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}
    {p : ℕ} {f : Hilbert q}

theorem centered_estimate (e : Estimates hk) (m p : ℕ) (hp : 2 ≤ p) :
    ∃ r C : ℝ, 0 < r ∧ r < 1 ∧ 0 ≤ C ∧
      ∀ (t n : ℕ) (a : (↥(cubes.box n) → A) → ℝ) (N : ℕ),
        let f := (Hilbert.tests q).expand (cubes.box n) a
        ∑ j ∈ range N, weight m j *
          lpNorm ((source hk).slice cubes j (centered hk t f)) p q.toMeasure ≤
          r^t * C * (weight (input m) n * lpNorm f (↑(2*p : ℕ)) q.toMeasure) := by
  let r := e.r ^ ((p:ℝ)⁻¹)
  let s := e.s ^ ((p:ℝ)⁻¹)
  have hpp : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hr := Real.rpow_pos_of_pos e.time_pos ((p:ℝ)⁻¹)
  have hs := Real.rpow_pos_of_pos e.space_pos ((p:ℝ)⁻¹)
  have hrp : r^p = e.r := Real.rpow_inv_natCast_pow e.time_pos.le (by omega)
  have hsp : s^p = e.s := Real.rpow_inv_natCast_pow e.space_pos.le (by omega)
  have ht : r < 1 := Real.rpow_lt_one e.time_pos.le e.time_lt (by positivity)
  have hu : s < 1 := Real.rpow_lt_one e.space_pos.le e.space_lt (by positivity)
  let Z := ∑' j, weight (m+1) j * s^j
  let L := weight (m+1) e.H + Z
  have hz : 0 ≤ Z := sum_nonneg hs m
  have hc := e.nonneg
  have hL := add_nonneg (zero_le_one.trans (weight_one (m+1) e.H)) hz
  refine ⟨r, L * (e.C+1) * 4,hr,ht,by unfold L; positivity,?_⟩
  intro t n a N f
  refine (single_word e t n a p hp hr hs hrp hsp m N).trans ?_
  have h₁ : weight (m+1) (cutoff e.H n) + Z ≤ L * weight (3*(m+1)) n := by
    unfold L
    rw [add_mul]
    exact add_le_add (radius e.H n m) (le_mul_of_one_le_right hz (weight_one _ _))
  have h₂ : e.C * (n+1:ℝ) + 1 ≤ (e.C+1)*(n+1:ℝ) := by
    rw [add_mul,one_mul]
    exact add_le_add le_rfl (by simp)
  have hf : 0 ≤ lpNorm f (↑(2*p : ℕ)) q.toMeasure := lpNorm_nonneg
  change (weight (m+1) (cutoff e.H n) + Z) *
    ((e.C*((n+1:ℝ)) + 1) * r^t * (4 * lpNorm f (↑(2*p : ℕ)) q.toMeasure)) ≤ _
  refine (mul_le_mul h₁ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₂ (pow_nonneg hr.le _)) (by positivity))
      (by positivity) (mul_nonneg hL (zero_le_one.trans (weight_one _ _)))).trans_eq ?_
  unfold input weight
  rw [pow_succ _ (3*(m+1))]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Moment
end
