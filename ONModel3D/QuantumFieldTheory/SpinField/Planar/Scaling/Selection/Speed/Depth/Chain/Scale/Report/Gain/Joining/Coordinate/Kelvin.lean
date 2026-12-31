module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Invert
import Mathlib.Tactic.Ring

/-! Hold the exterior block fixed by changing the Kelvin weight
in the interior word. All support and separation conditions are
preserved exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Reflection

open Filter Finset MeasureTheory Critical Stress QFTInfra.Foundation
open Critical.Interaction (Kernel)
open Stress.Geometry
open Stress.Multiple.Expansion.Window (Block Word Valid kelvin kelvin_acts)
open Stress.Shear.Net.Window (Atom)
open Spherical (Data Hall CompactBound)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ d C ε : ℝ}
    {I : Type*} {l : Filter I} {k : I → Kernel 2} {δ : I → ℝ}

theorem exterior (w : Word) (Δ : ℝ) : Stress.Shear.Net.Window.Exterior (w.block.invert Δ) := by
  have hu := Thermal.Infrared.Moving.Kelvin.exterior (2*Δ) w.l w.valid
  rw [mul_div_cancel_left₀ Δ (by norm_num : (2:ℝ) ≠ 0)] at hu
  exact hu

def adjusted (w : Word) (Δ d : ℝ) : Word where
  n := w.n
  l := w.l
  f := ((w.block.invert Δ).invert d).f
  valid := (exterior w Δ).valid d

theorem adjust_back (w : Word) (Δ d : ℝ) :
    (adjusted w Δ d).block.invert d = w.block.invert Δ :=
  Block.invert_twice (exterior w Δ).good d

theorem adjust_apply (w : Word) (Δ d : ℝ) (i : Fin w.n) (x : Point 2) :
    (adjusted w Δ d).f i x = QFTInfra.Foundation.radius x ^ (2*(d-Δ)) * w.f i x := by
  have h := Thermal.Infrared.Moving.Kelvin.good w.valid i
  change kelvin d (kelvin Δ (w.f i)) x = _
  rw [kelvin_acts d _ ((kelvin_acts _).good h),kelvin_acts Δ _ h,UniqueCFT.Kelvin.inv_inv]
  by_cases hx : x = 0
  · subst x
    rw [image_eq_zero_of_notMem_tsupport h.2,mul_zero,mul_zero,mul_zero]
  rw [← mul_assoc]
  change QFTInfra.Foundation.radius x ^ (2*d-6) * QFTInfra.Foundation.radius (QFTInfra.CFT.inversion x) ^ (2*Δ-6) * w.f i x = _
  rw [Stress.Insertion.Radial.inv_radius hx,← Real.rpow_neg_eq_inv_rpow,
    ← Real.rpow_add (Stress.Geometry.radius_pos hx),show 2*d-6 + -(2*Δ-6) = 2*(d-Δ) by ring]

def kelvinFactor {n : ℕ} (Δ d : ℝ) (y : Config 2 n) := ∏ j, QFTInfra.Foundation.radius (y j) ^ (2*(d-Δ))

theorem adjusted_mass (w : Word) (Δ d : ℝ) (y : Config 2 w.n) :
    Stress.Shear.Net.Window.mass (adjusted w Δ d).f y = kelvinFactor Δ d y * Stress.Shear.Net.Window.mass w.f y := by
  unfold kelvinFactor Stress.Shear.Net.Window.mass
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => adjust_apply w Δ d i (y i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Reflection
end
