module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import Mathlib.Tactic.FieldSimp

/-! The axial ball has positive inner radius. Its defining quadratic
inequality is homogeneous under inversion after multiplication by
the squared distance from the pole. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball

open Critical Critical.Interaction Collision QFTInfra.Foundation Matrix

variable {h r : ℝ} {x : Point 2}

theorem Shape.mem_iff (hs : Shape h r) :
    x ∈ axialBall h r ↔ radius x ^ 2 + 1 < 2 * h * x 0 := by
  have hd (y : Point 2) : radius y ^ 2 = y ⬝ᵥ y := UniqueCFT.radius_sq_eq_dotProduct y
  change radius (x - Pi.single 0 h) < r ↔ _
  rw [← sq_lt_sq₀ (show 0 ≤ radius _ from Real.sqrt_nonneg _) hs.pos.le, hd, hd]
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_single, single_dotProduct,
    Pi.sub_apply, Pi.single_eq_same]
  constructor <;> intro hx <;> linarith only [hs.fixed, hx]

theorem Shape.isOpen (hs : Shape h r) : IsOpen (axialBall h r) := by
  have he : axialBall h r = {y : Point 2 | radius y ^ 2 + 1 < 2 * h * y 0} :=
    Set.ext fun _ => hs.mem_iff
  rw [he]
  exact isOpen_lt ((radius_continuous.pow 2).add continuous_const)
    (continuous_const.mul (continuous_apply 0))

theorem Shape.nonempty (hs : Shape h r) : (axialBall h r).Nonempty := by
  refine ⟨Pi.single 0 h, ?_⟩
  change radius (Pi.single 0 h - Pi.single 0 h) < r
  simpa [radius] using hs.pos

theorem Shape.bounds (hs : Shape h r) (hx : x ∈ axialBall h r) :
    h-r < radius x ∧ radius x < h+r := by
  have hp := hs.pos.trans hs.away
  have ht : x 0 ≤ radius x :=
    (le_abs_self _).trans ((norm_le_pi_norm x 0).trans (norm_le_radius _))
  have he : (radius x - h) ^ 2 < r ^ 2 := by
    linarith only [hs.mem_iff.mp hx, hs.fixed, mul_le_mul_of_nonneg_left ht hp.le]
  obtain ⟨hl,hu⟩ := abs_lt_of_sq_lt_sq' he hs.pos.le
  constructor <;> linarith only [hl,hu]

theorem Shape.bounded (hs : Shape h r) : Bornology.IsBounded (axialBall h r) := by
  refine (Metric.isBounded_ball (x := (0 : Point 2)) (r := h+r)).subset fun y hy => ?_
  rw [Metric.mem_ball, dist_zero_right]
  exact (norm_le_radius _).trans_lt (hs.bounds hy).2

theorem Shape.not_mem (hs : Shape h r) : 0 ∉ axialBall h r := by
  intro hx
  have he := hs.mem_iff.mp hx
  simp only [Pi.zero_apply, mul_zero] at he
  exact (add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one).not_ge he.le

theorem Shape.inv (hs : Shape h r) (hx : x ∈ axialBall h r) :
    UniqueCFT.Kelvin.inv x ∈ axialBall h r := by
  have hn : x ≠ 0 := fun he => hs.not_mem (he ▸ hx)
  have hp := radius_pos hn
  have hi : radius (UniqueCFT.Kelvin.inv x) = (radius x)⁻¹ :=
    UniqueCFT.Kelvin.radius_inv hn
  rw [hs.mem_iff, hi]
  change (radius x)⁻¹ ^ 2 + 1 < 2 * h * ((radius x ^ 2)⁻¹ * x 0)
  field_simp
  linarith only [hs.mem_iff.mp hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball
