module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Source.Great
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Angular.Map
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A non-axial spherical rotation factors as a great-circle
reflection, complex conjugation, and a planar rotation. The only
finite pole in this factorization is the pole of the given map. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Rotation

open Set
open Corner (circle flip rotateSphere Rotations)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ComplexConjugate

def centre (a b : ℂ) := 2 * conj a / conj b

variable {a b z : ℂ}

theorem pole_eq (a b z : ℂ) (hb : b ≠ 0) :
    -conj b*z/2 + conj a = -conj b * (z - centre a b) / 2 := by
  have hc : conj b ≠ 0 := by simpa using hb
  rw [centre]
  field_simp
  ring

theorem off_pole (hb : b ≠ 0) (hz : -conj b*z/2 + conj a ≠ 0) : z ≠ centre a b := by
  rintro rfl
  rw [pole_eq _ _ _ hb,sub_self,mul_zero,zero_div] at hz
  exact hz rfl

theorem great_radius (h : ‖a‖^2 + ‖b‖^2 = 1) (hb : b ≠ 0) :
    (2/‖b‖)^2 = 4 + ‖centre a b‖^2 := by
  have h₀ := norm_ne_zero_iff.mpr hb
  rw [centre,norm_div,norm_mul,Complex.norm_conj,Complex.norm_conj]
  norm_num
  field_simp
  linear_combination -4 * h

theorem plane_case (a z : ℂ) :
    rotateSphere a 0 z = (a / conj a) * z := by
  rw [rotateSphere,map_zero,neg_zero,zero_mul,zero_div,add_zero,zero_add]
  ring

theorem oblique (h : ‖a‖^2 + ‖b‖^2 = 1) (hb : b ≠ 0)
    (hz : -conj b*z/2 + conj a ≠ 0) :
    rotateSphere a b z = (-b / conj b) * conj (circle (centre a b) (2/‖b‖) z) := by
  have hc : conj b ≠ 0 := by simpa using hb
  have ht : z - centre a b ≠ 0 := sub_ne_zero.mpr (off_pole hb hz)
  have hp : a * conj a + b * conj b = 1 := by
    rw [Complex.mul_conj',Complex.mul_conj']
    exact_mod_cast h
  have he : (((2/‖b‖)^2 : ℝ) : ℂ) = 4 / (b * conj b) := by
    rw [Complex.mul_conj']
    push_cast
    ring
  have hw : conj (centre a b) = 2*a/b := by
    rw [centre,map_div₀,map_mul,starRingEnd_self_apply,starRingEnd_self_apply,
      ← one_add_one_eq_two,map_add,map_one]
  rw [rotateSphere,div_eq_iff hz,pole_eq _ _ _ hb,circle,Complex.real_smul,map_add,map_mul,
    Complex.conj_ofReal,he,hw,Corner.flip,map_inv₀,starRingEnd_self_apply]
  calc
    _ = a * (z - centre a b) + 2 / conj b := by
      rw [centre]
      field_simp
      linear_combination 2 * hp
    _ = _ := by
      field_simp
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Rotation
