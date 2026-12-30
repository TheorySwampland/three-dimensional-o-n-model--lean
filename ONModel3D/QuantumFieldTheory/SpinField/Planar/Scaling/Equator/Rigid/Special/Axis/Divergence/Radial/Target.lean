module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Band
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Band

/-! The logarithmic target of the transverse column is the rescaled
squared norm of the corresponding component of the one-form. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial

open MeasureTheory
open Probe (Clock)
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law)
open Poisson (target)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {V : Plane → E →L[ℂ] E} {w : Fin 3 → ℝ × Plane → E}
    {σ : Measure EnergyPoint} {P : QFTInfra.Foundation.Point 2 → ℝ}

theorem Form.column_target (hw : Form C V w) (h : Clock C Ω) (hV : Shifts C V) (hσ : Law P σ)
    (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E)
    (hJ : ∀ z : Embedding.Site, J (Embedding.packet hσ z) = primitive w (z.1.val,z.2))
    (i : Fin 2) (v : ℝ) :
    target 8 1 ((column σ i).map Prod.fst) v =
      Real.exp (8*v) * ‖w i.succ (Real.exp v,0)‖^2 := by
  rw [target,mul_one,integral_map measurable_fst.aemeasurable (by fun_prop),integral_column,
    hw.side_laplace h hV hσ J hJ i (Real.exp_pos v)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial
