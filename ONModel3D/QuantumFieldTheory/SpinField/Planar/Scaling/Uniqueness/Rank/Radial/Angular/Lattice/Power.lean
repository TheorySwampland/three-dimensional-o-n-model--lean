module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Power.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Moment.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The one-radius calibration and the strict twist gain produce a
locally square-integrable power at all distinct continuum pairs. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice


open Critical Filter Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Shear.Net.Quadrature (tile)
open NonGaussian (betaChi twoPoint)
open Equator.Rigid (Measured)

open Wall.Read (gain)
open scoped Topology

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2}


theorem power (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q) (hh : 0 < gain Q) :
    ∃ α C : ℝ, 0 < α ∧ α < 3/2 ∧ 1 ≤ C ∧ ∀ᶠ i in atTop,
      let a := reciprocal (u i) (h.pos i)
      let b := gain Q * (probeUnit ν S f a).val
      ∀ x y : Point 2, x ≠ y →
        b*b*twoPoint ν (tile a x - tile a y) ≤ C * (1 + radius (x-y)^(-α)) := by
  obtain ⟨η,hg⟩ := Equator.Rigid.Growth.of_twist hν Current.bounded_twist
  obtain ⟨A,hA,ha⟩ := Power.uniform hν hg
  obtain ⟨B,hB,hb⟩ := Wall.Read.Word.moment_axis hν hS hf hw h hh
  refine ⟨3/2-η,max 1 (A*B),by linarith only [hg.small],by linarith only [hg.gap],
    le_max_left _ _,?_⟩
  filter_upwards [hb ⟨1,one_pos⟩] with i hi a b x y hxy
  have he : b*b*NonGaussian.Threshold.axial ν (u i) ≤ B := by
    simpa only [b,a,Wall.Read.Word.scale,Real.one_rpow,mul_one,reciprocal,
      div_inv_eq_mul,one_mul,Nat.ceil_natCast] using hi
  have hh' : 0 ≤ 1 + radius (x-y)^(-(3/2-η)) :=
    add_nonneg zero_le_one (Real.rpow_nonneg (radius_pos (sub_ne_zero.mpr hxy)).le _)
  refine (mul_le_mul_of_nonneg_left (ha (u i) (h.pos i) x y hxy)
    (mul_self_nonneg b)).trans ?_
  calc
    _ = A * (b*b*NonGaussian.Threshold.axial ν (u i)) *
        (1 + radius (x-y)^(-(3/2-η))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left he hA.le).trans (le_max_right ..)) hh'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice
end
