module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Flat.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual cap mass has a fixed positive floor. Remove its
linear Taylor terms after obtaining the numerator expansion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Taylor

open Set

theorem flatMass_upper : ∃ M : ℝ, 0 < M ∧ ∀ s ∈ Icc (0:ℝ) 1, flatMass s ≤ M := by
  obtain ⟨C,hC,h⟩ := flatMass_taylor
  have hp := flatMass_pos (s := 0) ⟨le_rfl,zero_le_one⟩
  refine ⟨flatMass 0 + |flatMassSlope| + C,by positivity,?_⟩
  intro s hs
  have hh := (abs_le.mp (h s hs)).2
  have he := mul_le_mul_of_nonneg_left (le_abs_self flatMassSlope) hs.1
  have hl := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg flatMassSlope)
  have hv : C*s^2 ≤ C*1 := mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ hs.1 hs.2 2).trans_eq (one_pow _)) hC
  linarith only [hh,he,hl,hv]

theorem divide (a b : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ x z D : ℝ, 0 ≤ D ∧ ∀ {s y : ℝ}, s ∈ Icc (0:ℝ) 1 →
      |y * flatMass s - (a+b*s)| ≤ C*s^2 → |y - (x+z*s)| ≤ D*s^2 := by
  obtain ⟨K,hK,h⟩ := flatMass_taylor
  obtain ⟨m,hm,hl⟩ := flatMass_lower
  have hp := flatMass_pos (s := 0) ⟨le_rfl,zero_le_one⟩
  let x := a / flatMass 0
  let z := (b - x*flatMassSlope) / flatMass 0
  let A := C + K*(|x|+|z|) + |flatMassSlope*z|
  refine ⟨x,z,A/m,by unfold A; positivity,?_⟩
  intro s y hs hy
  have hx : x * flatMass 0 = a := div_mul_cancel₀ _ hp.ne'
  have hz : z * flatMass 0 = b - x * flatMassSlope := div_mul_cancel₀ _ hp.ne'
  have he : |x+z*s| ≤ |x|+|z| := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul,abs_of_nonneg hs.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hs.2
  have hu := mul_le_mul (h s hs) he (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hu
  have hq : |flatMassSlope*z*s^2| ≤ |flatMassSlope*z| * s^2 :=
    (abs_mul _ _).trans_le (by rw [abs_of_nonneg (sq_nonneg s)])
  have hf : m * |y - (x+z*s)| ≤ A*s^2 := by
    refine (mul_le_mul_of_nonneg_right (hl s hs) (abs_nonneg _)).trans ?_
    rw [← abs_of_pos (flatMass_pos hs),← abs_mul,abs_le]
    unfold A
    constructor <;> linarith only [abs_le.mp hy,abs_le.mp hu,abs_le.mp hq,hx,
      congrArg (· * s) hz]
  rw [show A/m*s^2 = A*s^2/m by ring,le_div_iff₀' hm]
  exact hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Taylor
