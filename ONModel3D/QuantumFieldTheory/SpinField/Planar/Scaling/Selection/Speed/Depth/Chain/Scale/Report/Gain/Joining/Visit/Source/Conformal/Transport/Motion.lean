module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Conformal.Transport.Constant
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Translation in inverted coordinates has the Ward velocity and the corresponding opposite logarithmic scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed.Moving

open UniqueCFT.Rigidity.Ward
open UniqueCFT.Rigidity.Profile (place separation Config)
open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (inversion)
open Stress.Geometry (radius_sq radius_pos)
open Stress.Insertion.Radial (inv_twice inv_injective inv_radius)
open Filter Finset
open scoped Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {z : ℝ → Point 2} {b : Point 2} {t : ℝ}

theorem square (hz : HasDerivAt z b t) :
    HasDerivAt (fun u => radius (z u)^2) (2 * (b ⬝ᵥ z t)) t := by
  simp only [radius_sq,dotProduct,Finset.mul_sum]
  refine HasDerivAt.fun_sum (fun i _ => ?_)
  exact ((hasDerivAt_pi.mp hz i).mul (hasDerivAt_pi.mp hz i)).congr_deriv (by ring)

theorem logarithm (hz : HasDerivAt z b t) (ht : z t ≠ 0) :
    HasDerivAt (fun u => Real.log (radius (z u)^2))
      (-(Velocity.mk 0 b).scale (inversion (z t))) t := by
  have hs := (square hz).log (pow_ne_zero 2 (radius_pos ht).ne')
  refine hs.congr_deriv ?_
  rw [Velocity.scale,inversion,dotProduct_smul,smul_eq_mul]
  ring

theorem position (hz : HasDerivAt z b t) (ht : z t ≠ 0) :
    HasDerivAt (fun u => inversion (z u)) ((Velocity.mk 0 b).field (inversion (z t))) t := by
  have hh := (radius_pos ht).ne'
  have hs := ((square hz).inv (pow_ne_zero 2 hh)).smul hz
  refine hs.congr_deriv ?_
  rw [Velocity.field,Velocity.scale,← radius_sq,inv_radius ht,inversion,dotProduct_smul,
    smul_eq_mul]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,Pi.inv_apply,smul_eq_mul]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed.Moving
end
