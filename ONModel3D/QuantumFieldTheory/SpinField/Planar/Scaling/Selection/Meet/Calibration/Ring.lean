module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker.Ring
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Use the two exterior separation tests on unnormalized sphere
readings. The pair calibration consumes a controlled part of the margin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration

open Real Filter Finset

open MeasureTheory Marker

variable {Ω : Type*} {I : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y O : I → MeasurableSpace Ω} {f : I → Ω → ℝ} {u : I → ℝ} {δ K : ℝ}

/-- True calibrated representatives, with the pair indexed by its own
separation for each leg. -/
def normalized (u : I → ℝ) (f : I → Ω → ℝ) (i : I) :=
  (√(u i))⁻¹ • f i

private theorem integral_scale (m : MeasurableSpace Ω) (g W : Ω → ℝ) (a : ℝ) (d : ℕ) :
    (∫ x, μ[(a • g)^d | m] x * W x ∂μ) - ∫ x, (a • g) x ^ d * W x ∂μ =
      a^d * ((∫ x, μ[g^d | m] x * W x ∂μ) - ∫ x, g x ^ d * W x ∂μ) := by
  have he : (a • g)^d = a^d • g^d := by
    ext x
    simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [mul_sub, ← integral_const_mul, ← integral_const_mul, he]
  congr 1
  · apply integral_congr_ae
    filter_upwards [condExp_smul (μ := μ) (a^d) (g^d) m] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
  · apply integral_congr_ae
    filter_upwards with x
    rw [Pi.smul_apply, smul_eq_mul, mul_pow, mul_assoc]

/-- Pass the separation estimate on the bounded raw marks to the true
units. Only the two first powers are tested against the exterior. -/
theorem ring (hr : Ring μ Y O f 1 δ) (hk : 1 ≤ K) (hu : ∀ i, (√(u i))⁻¹ ≤ K) :
    Ring μ Y O (normalized u f) K (K^2 * δ) := by
  refine ⟨hk, mul_nonneg (sq_nonneg _) hr.nonneg, hr.inside, hr.outside, hr.rings,
    fun i j h => (hr.surface i j h).const_smul _, fun i => (hr.measured i).const_smul _,
    ?_, ?_⟩
  · intro i
    filter_upwards [hr.bound i] with x hx
    rw [normalized, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ (√(u i))⁻¹)]
    exact (mul_le_of_le_one_right (by positivity) hx).trans (hu i)
  intro i d hd B hB W hw hb
  rw [normalized, integral_scale, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ ((√(u i))⁻¹)^d), mul_assoc]
  refine mul_le_mul ?_ (hr.separate i d hd B hB W hw hb) (abs_nonneg _) (sq_nonneg _)
  exact (pow_le_pow_left₀ (by positivity) (hu i) d).trans
    (pow_le_pow_right₀ hk (by omega))

/-- The loss from changing units is paid by half the thickness
exponent at a sufficiently large depth. -/
theorem thickness {J : ℕ} {κ θ c : ℝ} (hκ : 0 ≤ κ) (hc : 0 ≤ c)
    (hj : 1 ≤ (J:ℝ)) (hu : 2*κ+c+1 ≤ θ * J) (hd : δ ≤ exp (-2*θ*(J:ℝ)^3)) :
    exp (κ * J) ^ 2 * δ ≤ exp (-θ*(J:ℝ)^3) := by
  refine (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans ?_
  rw [sq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h₂ : (J:ℝ) ≤ (J:ℝ)^2 := le_self_pow₀ hj (by decide)
  have h₀ : 2*κ ≤ θ * J := by linarith only [hu,hc]
  linarith only [mul_le_mul_of_nonneg_right h₀ (sq_nonneg (J:ℝ)),
    mul_le_mul_of_nonneg_left h₂ hκ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration
