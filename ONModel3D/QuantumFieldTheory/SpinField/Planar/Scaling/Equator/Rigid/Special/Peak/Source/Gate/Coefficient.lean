module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Gate.Normalization
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Length
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Relative changes of both quadratic factors of the length
have bounded coefficients on a patch. Their difference also
remains bounded after multiplication by the center depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Gate

open Real Motion
open QFTInfra.Foundation (Point)

def coeff (s : ℝ) (x : Point 2) (A : ℝ) : Coefficient :=
  ((s*A/(2*D s x)) • x, s*A^2/D s x)

variable {s u A : ℝ} {x : Point 2}

theorem factor (hs : 0 ≤ s) (x : Point 2) (A : ℝ) (v : Point 2) :
    D s (x + A • v) = D s x * polynomial (coeff s x A) v := by
  have hp := D_pos hs x
  simp only [polynomial,coeff,smul_dotProduct,smul_eq_mul]
  field_simp
  simp only [D,Q,quadratic_add,dotProduct_smul,smul_eq_mul,quadratic_smul]
  ring

theorem factor_pos (hs : 0 ≤ s) (x : Point 2) (A : ℝ) (v : Point 2) :
    0 < polynomial (coeff s x A) v := by
  have hh := D_pos hs (x+A • v)
  rw [factor hs] at hh
  exact pos_of_mul_pos_right hh (D_pos hs x).le

theorem coeff_le (hs : 0 ≤ s) (ha : 0 < A) (hx : A ≤ ‖x‖) :
    ‖coeff s x A‖ ≤ 4*A/‖x‖ := by
  have hp := D_pos hs x
  have hq : s*‖x‖^2 ≤ 4*D s x := by
    unfold D Q
    linarith only [mul_le_mul_of_nonneg_left (Lattice.quadratic_lower x) hs]
  have hu := ha.trans_le hx
  rw [coeff,Prod.norm_def,max_le_iff,norm_smul,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  constructor
  · field_simp
    linarith only [hq,hp]
  field_simp
  linarith only [hq,mul_le_mul_of_nonneg_left hx (mul_nonneg hs hu.le)]

def mark (s u : ℝ) (x : Point 2) := (√s*u) • x

def fixed (s u : ℝ) (x : Point 2) (A : ℝ) : Fixed :=
  let d := coeff s x A
  let e := coeff (u^2*s) x A
  (d,e,depth (mark s u x) • (e-d),√s*u*A)

theorem fixed_norm (hs : 0 ≤ s) (hu : 0 ≤ u) (ha : 0 < A)
    (hx : A ≤ ‖x‖/100) (hr : √s*u*A ≤ 1) : ‖fixed s u x A‖ ≤ 16 := by
  have hx' : A ≤ ‖x‖ := by linarith only [hx,ha]
  have h := ha.trans_le hx'
  have he := coeff_le (show 0 ≤ u^2*s by positivity) ha hx'
  have hd := coeff_le hs ha hx'
  have hv : 4*A/‖x‖ ≤ 16 := (div_le_iff₀ h).mpr (by linarith only [hx',ha])
  unfold fixed
  refine max_le (hd.trans hv) (max_le (he.trans hv) (max_le ?_ ?_))
  · rw [norm_smul,Real.norm_of_nonneg (depth_pos _).le]
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add he hd))
      (depth_pos _).le).trans ?_
    rw [← add_div,← mul_div_assoc,div_le_iff₀ h,depth,mark,norm_smul,
      Real.norm_of_nonneg (by positivity)]
    linarith only [hx',mul_le_mul_of_nonneg_right hr h.le]
  rw [Real.norm_of_nonneg (by positivity)]
  linarith only [hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Gate
end
