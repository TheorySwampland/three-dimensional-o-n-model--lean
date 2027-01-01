module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Physical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Center the carried sensor at the moving point. In coordinates
of its own width its distortion parameter is proportional to that width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

variable {t s u : ℝ} {x y q z : Point 2}

def slot (q : Point 2) (u : ℝ) := 1+u*quadratic q

def skew (q : Point 2) (u h : ℝ) := (-(h*u)/slot q u) • q

def localPoint (q : Point 2) (u h : ℝ) (z : Point 2) :=
  (slot q u)⁻¹ • q + (h/slot q u^2) • z

theorem slot_pos (q : Point 2) (hu : 0 ≤ u) : 0 < slot q u :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg hu (quadratic_nonneg _))

theorem denominator_slot (q : Point 2) (hu : 0 ≤ u) (h : ℝ) (z : Point 2) :
    denominator q (localPoint q u h z) (-u) =
      denominator (skew q u h) z 1 / slot q u^2 := by
  simp only [denominator,localPoint,skew,quadratic_add,quadratic_smul,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,self_dot]
  have hp := slot_pos q hu
  field_simp
  unfold slot
  ring

theorem centered_coefficient (q : Point 2) (hu : 0 ≤ u) (h : ℝ) (z : Point 2) :
    (slot q u)⁻¹ - u * quadratic (localPoint q u h z) -
      denominator q (localPoint q u h z) (-u) =
      h/slot q u^2 * quadratic z * (-(h*u)/slot q u) := by
  simp only [denominator,localPoint,quadratic_add,quadratic_smul,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,self_dot]
  have hp := slot_pos q hu
  field_simp
  unfold slot
  ring

theorem centered_path (q : Point 2) (hu : 0 ≤ u) (h : ℝ) (z : Point 2)
    (hd : 0 < denominator (skew q u h) z 1) :
    path q (localPoint q u h z) (-u) - q = h • path (skew q u h) z 1 := by
  let a := slot q u
  let w := localPoint q u h z
  let d := denominator q w (-u)
  let b := denominator (skew q u h) z 1
  have hp : 0 < a := slot_pos q hu
  have he : d = b/a^2 := denominator_slot q hu h z
  have hd' : 0 < d := he.symm ▸ div_pos hd (sq_pos_of_pos hp)
  have hg : h/a^2 * (d)⁻¹ = h*b⁻¹ := by
    rw [he]
    field_simp
  have hn : w + (-u * quadratic w) • q - d • q =
      (h/a^2) • (z + (1 * quadratic z) • skew q u h) := by
    have hc : a⁻¹-u * quadratic w-d = h/a^2*quadratic z*(-(h*u)/a) :=
      centered_coefficient q hu h z
    rw [skew,one_mul,smul_add,smul_smul,smul_smul]
    change a⁻¹ • q + (h/a^2) • z + (-u * quadratic w) • q - d • q =
      (h/a^2) • z + (h/a^2 * quadratic z * (-(h*u)/a)) • q
    rw [← hc]
    module
  change d⁻¹ • (w + (-u * quadratic w) • q) - q =
    h • b⁻¹ • (z + (1 * quadratic z) • skew q u h)
  exact by
    have ht := congrArg (d⁻¹ • ·) hn
    rw [smul_sub,inv_smul_smul₀ hd'.ne',smul_smul,mul_comm d⁻¹,hg,← smul_smul h b⁻¹] at ht
    exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion
end
