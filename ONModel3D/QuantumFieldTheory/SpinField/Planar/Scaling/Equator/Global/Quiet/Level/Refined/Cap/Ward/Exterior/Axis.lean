module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Exterior.Shear
import Mathlib.Tactic.Ring

/-! The time component and the two spatial components of the shifted
special field on the time-zero plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Exterior

open Critical Filter
open Equator.Rigid (normalizedKernel)
open QFTInfra.Foundation (Point Config radius)
open Planar.Recovery.Plane.Footprint (planeLift)
open Stress.Insertion.Radial (Good Primary Eigen Lowest K₀ Word raw lin_raw)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {n : ℕ} {x w : Config 2 n}
    (T : Component Q Δ) (l : Fin n → Fin 2)
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)
local notation "H" => value T.vector l

variable {a : Point 2}

theorem time (hx : Good (image x)) (ha : a 0 = 0) :
    action Δ H x a 0 = 2*(a 1 * value T.first.val l x + a 2 * value T.second.val l x) -
      radius a^2 * translationDerivative H x 0 := by
  rw [expansion T.system.geometry.conformal T.system.geometry.bounded T.eigen T.lowest
    l hx,ha,first T l hx,second T l hx]
  ring

theorem horizontal (hx : Good (image x)) (ha : a 0 = 0) :
    action Δ H x a 1 = 6*a 1 * H x +
      2*a 1*(a 1 * translationDerivative H x 1 + a 2 * translationDerivative H x 2) -
      radius a^2 * translationDerivative H x 1 := by
  rw [expansion T.system.geometry.conformal T.system.geometry.bounded T.eigen T.lowest
    l hx,ha,twist_same,transverse T l hx]
  ring

theorem vertical (hx : Good (image x)) (ha : a 0 = 0) :
    action Δ H x a 2 = 6*a 2 * H x +
      2*a 2*(a 1 * translationDerivative H x 1 + a 2 * translationDerivative H x 2) -
      radius a^2 * translationDerivative H x 2 := by
  rw [expansion T.system.geometry.conformal T.system.geometry.bounded T.eigen T.lowest
    l hx,ha,twist_same,twist_swap H x 1 2,transverse T l hx]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Exterior
end
