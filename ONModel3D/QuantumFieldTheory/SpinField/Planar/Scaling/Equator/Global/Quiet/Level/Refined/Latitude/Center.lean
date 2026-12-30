module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Angular.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Shape.Region
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Move the initial latitude centre to the pole of the chart. The
inverse has the same form with the sign reversed. The larger disk of
angular radius one stays a positive distance from the singularity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Latitude

open Filter Metric Real Set
open Loop (patch)
open UniqueCFT.Entropy.Sweep (magnify)
open UniqueCFT.Entropy.Sweep.ArcLoop (orbit_re orbit_im orbit_norm)
open scoped Topology ComplexConjugate

variable {θ r s t h ε : ℝ} {z w : ℂ}

open Corner.Shape (angle radius)
open UniqueCFT.Entropy.Sweep (direction norm_mul_direction)

variable {q : ℝ}

open Corner.Angular (spin denom)

def axis (θ : ℝ) := sin θ / (1+cos θ)

def center (q : ℝ) (z : ℂ) : ℂ := 2*(z+2*q)/(2-q*z)

theorem center_eq (q : ℝ) : center q = spin q 2 := by
  funext z
  rw [center,spin,denom,Complex.conj_ofReal,Complex.ofReal_ofNat,show
    (2:ℂ) - q*z = 2*(1 - 2*q*z/4) by ring,mul_div_mul_left _ _ two_ne_zero]

theorem inverse_pole (hn : 2 - q*z ≠ 0) : 2 - (-q:ℝ)*center q z ≠ 0 := by
  have hp : ((1:ℂ)+(q:ℂ)^2) ≠ 0 := by
    exact_mod_cast (show (1:ℝ)+q^2 ≠ 0 from (by positivity : 0 < 1+q^2).ne')
  rw [center,Complex.ofReal_neg,show
    (2:ℂ) - -(q:ℂ) * (2*(z+2*q)/(2-q*z)) = 4*(1+(q:ℂ)^2)/(2-q*z) by field_simp; ring]
  exact div_ne_zero (mul_ne_zero (by norm_num) hp) hn

theorem center_inverse (hn : 2 - q*z ≠ 0) : center (-q) (center q z) = z := by
  have he : center q z * (2-q*z) = 2*(z+2*q) := div_mul_cancel₀ _ hn
  rw [center,div_eq_iff (inverse_pole hn),Complex.ofReal_neg]
  linear_combination he

theorem axis_range (ht : θ ∈ belt) : axis θ ∈ Ioc 0 (3/2) := by
  have hh : 0 < 1+cos θ := by linarith only [cos_lower ht]
  refine ⟨div_pos (sin_pos_belt ht) hh,(div_le_iff₀ hh).mpr ?_⟩
  linarith only [cos_lower ht,sin_le_one θ]

theorem axis_values (ht : θ ∈ belt) :
    (1+axis θ^2)*sin θ = 2*axis θ ∧ (1+axis θ^2)*cos θ = 1-axis θ^2 := by
  have hh : 0 < 1+cos θ := by linarith only [cos_lower ht]
  have he : (1+axis θ^2)*(1+cos θ) = 2 := by
    rw [axis]
    field_simp
    linarith only [sin_sq_add_cos_sq θ]
  refine ⟨?_,by linarith only [he]⟩
  rw [show sin θ = axis θ * (1+cos θ) from (div_mul_cancel₀ _ hh.ne').symm]
  rw [mul_left_comm,he,mul_comm]

theorem radius_one : radius 1 ≤ 6/5 := by
  have hc := one_sub_sq_div_two_le_cos (x := 1/2)
  have hh : 0 < cos (1/2) := by linarith only [hc]
  rw [radius,tan_eq_sin_div_cos,← mul_div_assoc,div_le_iff₀ hh]
  linarith only [hc,sin_le (by norm_num : (0:ℝ) ≤ 1/2)]

theorem center_regular (ht : θ ∈ belt) (hz : ‖z‖ ≤ radius 1) : 2 - axis θ*z ≠ 0 := by
  intro he
  have hi := congrArg norm (sub_eq_zero.mp he)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (axis_range ht).1.le,
    Complex.norm_ofNat] at hi
  have ha := mul_le_mul (axis_range ht).2 (hz.trans radius_one) (norm_nonneg _) (by norm_num)
  linarith only [hi,ha]

theorem denom_regular (ht : θ ∈ belt) (hz : ‖z‖ ≤ radius 1) : denom (axis θ) 2 z ≠ 0 := by
  intro he
  apply center_regular ht hz
  rw [denom,Complex.ofReal_ofNat] at he
  linear_combination (2:ℂ) * he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Latitude
