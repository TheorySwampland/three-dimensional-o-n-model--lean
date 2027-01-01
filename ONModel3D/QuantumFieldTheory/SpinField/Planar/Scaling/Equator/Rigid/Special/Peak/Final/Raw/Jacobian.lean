module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Physical
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The motion of the sampling center is a radial stretch. Its
radial derivative is between one and three times the tangential one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

variable {t s u : ℝ} {x y q z : Point 2}

def stretch (s : ℝ) (x : Point 2) (u : ℝ) :=
  1 + 2*Q s x*(1-u)/(D s x*(1+u*Q s x))

def jacobian (t s : ℝ) (x : Point 2) (u : ℝ) :=
  (exp t * J s x u)^3 * stretch s x u

theorem stretch_range (hs : 0 ≤ s) (x : Point 2) (hu : u ∈ Icc (0:ℝ) 1) :
    stretch s x u ∈ Icc (1:ℝ) 3 := by
  have hq := Q_nonneg hs x
  have hp := hu.1
  have hd := D_pos hs x
  have ht := sub_nonneg.mpr hu.2
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  rw [stretch,add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity),D]
  linarith only [hq,mul_nonneg hp hq,mul_nonneg hp (sq_nonneg (Q s x))]

theorem jacobian_pos (t : ℝ) (hs : 0 ≤ s) (x : Point 2) (hu : u ∈ Icc (0:ℝ) 1) :
    0 < jacobian t s x u :=
  mul_pos (pow_pos (mul_pos (exp_pos _) (J_pos hs _ hu.1)) _)
    (zero_lt_one.trans_le (stretch_range hs _ hu).1)

theorem Q_direction (s : ℝ) (x v : Point 2) :
    HasDerivAt (fun r : ℝ => Q s (x+r • v)) (s/2 * (x ⬝ᵥ v)) 0 := by
  have h (i : Fin 3) : HasDerivAt (fun r : ℝ => (x + r • v) i) (v i) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (x i)
  have hd (i : Fin 3) := (h i).mul (h i)
  have hq (x v : Point 2) : x ⬝ᵥ v = x 0*v 0+x 1*v 1+x 2*v 2 :=
    Fin.sum_univ_three _
  simp only [Q,quadratic_dot,hq]
  convert ((((hd 0).add (hd 1)).add (hd 2)).div_const 4).const_mul s using 1
  simp only [zero_smul,add_zero]
  ring

theorem J_direction (hs : 0 ≤ s) (x v : Point 2) (hu : 0 ≤ u) :
    HasDerivAt (fun r : ℝ => J s (x+r • v) u)
      (((1-u)*s/2/(1+u*Q s x)^2) * (x ⬝ᵥ v)) 0 := by
  have hd := Q_direction s x v
  have hq := Q_nonneg hs x
  have hp : 0 < 1+u*Q s x := by positivity
  have hh := (hd.const_add 1).div ((hd.const_mul u).const_add 1)
    (show 1+u*Q s (x+(0:ℝ) • v) ≠ 0 by simpa using hp.ne')
  convert hh using 1
  · rfl
  simp only [zero_smul,add_zero]
  ring

theorem moving_differentiable (t : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    Differentiable ℝ (fun y => moving t s y u) := by
  have hd : ∀ x : Point 2, 1+u*Q s x ≠ 0 := fun x => ne_of_gt
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hu (Q_nonneg hs x)))
  have hc : ContDiff ℝ 1 (fun y => Q s y) := by
    simp only [Q,quadratic_dot,dotProduct]
    fun_prop
  have hj : ContDiff ℝ 1 (fun y => J s y u) :=
    (contDiff_const.add hc).div (contDiff_const.add (contDiff_const.mul hc)) hd
  exact ((contDiff_const.mul hj).neg.smul contDiff_id).differentiable (by simp)

theorem moving_tangent (t : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u) (x v : Point 2) :
    fderiv ℝ (fun y => moving t s y u) x v =
      (-(exp t * J s x u)) • v +
        (-(exp t * ((1-u)*s/2/(1+u*Q s x)^2)) * (x ⬝ᵥ v)) • x := by
  refine (((moving_differentiable t hs hu x).hasFDerivAt.hasLineDerivAt v).unique ?_)
  have hd : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hh := ((J_direction hs x v hu).const_mul (exp t)).neg.smul hd
  unfold HasLineDerivAt
  convert hh using 1
  · rfl
  simp only [Pi.neg_apply,zero_smul,add_zero,mul_assoc,neg_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion
end
