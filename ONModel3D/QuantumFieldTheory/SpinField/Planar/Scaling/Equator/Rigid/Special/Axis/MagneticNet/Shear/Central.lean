module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! A boost conjugates a geometric shear to a shear of scaled parameter.
If the two choices of lift differ by a central motion, then the shear
lifts commute. Doubling the parameters forces each commutator to have
cube one, and divisibility of the shear parameter removes this torsion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Shear

open scoped commutatorElement

variable {G : Type*} [Group G]

/-- Central with respect to the chosen boosts and null shears. -/
structure Central (B P : ℝ → G) (Z : G) : Prop where
  boost : ∀ r > 0, Commute Z (B r)
  shear : ∀ b, Commute Z (P b)

variable {B P : ℝ → G} {x y z : G}

theorem Central.inv (h : Central B P x) : Central B P x⁻¹ :=
  ⟨fun r hr => (h.boost r hr).inv_left, fun b => (h.shear b).inv_left⟩

theorem Central.mul (hx : Central B P x) (hy : Central B P y) : Central B P (x * y) :=
  ⟨fun r hr => (hx.boost r hr).mul_left (hy.boost r hr),
    fun b => (hx.shear b).mul_left (hy.shear b)⟩

theorem same_left (h : Commute (y⁻¹ * x) z) : ⁅x,z⁆ = ⁅y,z⁆ := by
  calc
    ⁅x,z⁆ = ⁅y * (y⁻¹ * x),z⁆ := by rw [mul_inv_cancel_left]
    _ = ⁅y,z⁆ := by rw [commutatorElement_mul_left_eq_conj_mul,h.commutator_eq]; simp

theorem same_right (h : Commute (y⁻¹ * x) z) : ⁅z,x⁆ = ⁅z,y⁆ := by
  rw [← commutatorElement_inv x,← commutatorElement_inv y,same_left h]

variable (hadd : ∀ b c, Central B P ((P (b+c))⁻¹ * (P b * P c)))
    (hscale : ∀ r > 0, ∀ b, Central B P ((P (r*b))⁻¹ * (B r * P b * (B r)⁻¹)))

include hadd

theorem central_pair (b c : ℝ) : Central B P ⁅P b,P c⁆ := by
  have h₁ := hadd c b
  rw [add_comm c] at h₁
  have h := h₁.inv.mul (hadd b c)
  rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at h
  have he : (P c * P b)⁻¹ * (P b * P c) = (P b * P c) * (P c * P b)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq,((h.shear c).mul_right (h.shear b)).eq,mul_inv_cancel_left]
  rw [he,mul_inv_rev,← mul_assoc] at h
  exact h

private theorem add_pair (b c d : ℝ) :
    ⁅P (b+c), P d⁆ = ⁅P c, P d⁆ * ⁅P b, P d⁆ := by
  rw [← same_left ((hadd b c).shear d),commutatorElement_mul_left_eq_conj_mul,
    ← (central_pair hadd c d |>.shear b).eq,mul_inv_cancel_right]

private theorem double_pair (b c : ℝ) : ⁅P (2*b),P c⁆ = ⁅P b,P c⁆ ^ 2 := by
  rw [two_mul,add_pair hadd,pow_two]

include hscale

private theorem scale_pair (r : ℝ) (hr : 0 < r) (b c : ℝ) :
    ⁅P (r*b),P (r*c)⁆ = ⁅P b,P c⁆ := by
  have hs := hscale r hr c
  have hh := hs.boost r hr
  have he := (hh.mul_right (hs.shear b)).mul_right hh.inv_right
  rw [← same_left ((hscale r hr b).shear (r*c)),← same_right he,
    ← conjugate_commutatorElement,← ((central_pair hadd b c).boost r hr).eq,
    mul_inv_cancel_right]

private theorem cube (b c : ℝ) : ⁅P b,P c⁆ ^ 3 = 1 := by
  have h := scale_pair hadd hscale 2 zero_lt_two b c
  rw [double_pair hadd,← commutatorElement_inv _ (P b),double_pair hadd,← inv_pow,
    commutatorElement_inv,← pow_mul] at h
  calc
    ⁅P b,P c⁆ ^ 3 = ⁅P b,P c⁆ ^ 3 * ⁅P b,P c⁆ * ⁅P b,P c⁆⁻¹ :=
      (mul_inv_cancel_right _ _).symm
    _ = 1 := by rw [← pow_succ,show 3 + 1 = 2 * 2 by rfl,h,mul_inv_cancel]

theorem shear_commute (b c : ℝ) : Commute (P b) (P c) := by
  apply commutatorElement_eq_one_iff_commute.mp
  let t := b/3
  have he : t + 2*t = b := by unfold t; ring
  calc
    ⁅P b,P c⁆ = ⁅P (t+2*t),P c⁆ := by rw [he]
    _ = 1 := by rw [add_pair hadd,double_pair hadd,← pow_succ,cube hadd hscale]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Shear
