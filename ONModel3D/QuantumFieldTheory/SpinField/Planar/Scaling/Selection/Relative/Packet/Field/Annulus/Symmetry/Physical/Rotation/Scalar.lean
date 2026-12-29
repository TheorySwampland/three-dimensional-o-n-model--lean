module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Rotation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Spin
import StressTensor.IsingIII.RadialSpin.Odd.Speed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! Halving the angular velocity turns a fixed quarter-turn into a
fixed half-turn with speed strictly below two. The dyadic argument
therefore applies directly to the reparametrized orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Rotation

open StressTensor.Unitarity Real
open Stress.Visible.Spin (Turn)
open Thermal.Dose.Leg.Rotation (positive)
open Current.Lattice.Sector (still)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J : E →ₗ[ℝ] E} {A : Angular E} {d : ℝ}

private def slow (R : Turn J) : Turn ((1/2 : ℝ) • J) where
  move t := R.move ((1/2)*t)
  zero v := by rw [mul_zero,R.zero]
  add t s v := by rw [mul_add,R.add]
  isometry t := R.isometry _
  velocity v := by
    have hh := (R.deriv ((1/2)*0) v).scomp 0 ((hasDerivAt_id' (0:ℝ)).const_mul (1/2))
    simpa only [Function.comp_def,mul_one,mul_zero,R.zero,LinearMap.smul_apply] using hh

variable [FiniteDimensional ℝ E]

theorem scalar (hp : A.Positive d) (hd : d ≤ 3) (R : Turn A.X) (u : E)
    (hu : R.move (π/2) u = u) (θ : ℝ) : R.move θ u = u := by
  have hv : ∀ v : E, v ≠ 0 → ‖((1/2 : ℝ) • A.X) v‖ < 2 * ‖v‖ := by
    intro v hv
    have hs := StressTensor.IsingIII.RadialSpin.Odd.strict_speed A hp
      (show (1:ℝ) ≤ 3 by norm_num) (by linarith only [hd]) v hv
    rw [LinearMap.smul_apply,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith only [hs,norm_pos_iff.mpr hv]
  have hz := still (slow R) hv (u := u) (by
    change R.move ((1/2)*π) u = u
    rwa [show (1/2)*π = π/2 by ring])
  rw [LinearMap.smul_apply,smul_eq_zero] at hz
  have hj := hz.resolve_left (by norm_num)
  have hm (t : ℝ) : HasDerivAt (fun s => R.move s u) 0 t := by
    simpa only [← R.commute t u,hj,map_zero] using R.deriv t u
  exact (is_const_of_deriv_eq_zero (f := fun s => R.move s u)
    (fun t => (hm t).differentiableAt) (fun t => (hm t).deriv) θ 0).trans (R.zero u)

theorem scalarY (hp : A.Positive d) (hd : d ≤ 3) (R : Turn A.Y) (u : E)
    (hu : R.move (π/2) u = u) (θ : ℝ) : R.move θ u = u :=
  scalar (positive hp) hd R u hu θ

theorem scalarZ (hp : A.Positive d) (hd : d ≤ 3) (R : Turn A.Z) (u : E)
    (hu : R.move (π/2) u = u) (θ : ℝ) : R.move θ u = u :=
  scalar (positive (positive hp)) hd R u hu θ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Rotation
end
