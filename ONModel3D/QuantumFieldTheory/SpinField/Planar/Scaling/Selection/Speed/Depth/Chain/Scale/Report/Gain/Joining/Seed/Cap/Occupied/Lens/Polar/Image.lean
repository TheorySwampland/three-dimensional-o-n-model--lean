module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Encode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Monic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Geometry
import Mathlib.Tactic.Linarith

/-! In the native stereographic chart the equator has radius two.
Rescale both centers and leg units before forming the radial vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Polar

open Network Network.Flow
open Network.Flow.Mark (Leg token)
open Critical.Interaction (Kernel)
open Stress (magneticExtension)
open Spherical (Hall)
open Mobius.Table (monic)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {K : Kernel 2} {δ : ℝ} {n : ℕ}

def shrink : Flow.Sphere := (0,⟨1/2,by norm_num⟩)

def unitTable (δ : ℝ) : Mark.Space ℝ →ₐ[ℝ] Mobius.Table :=
  (Mark.encode δ).comp (Mark.affine ℝ shrink)

def image (K : Kernel 2) (δ : ℝ) : Mark.Space ℝ →ₗ[ℝ] Hall K δ :=
  (Mobius.Table.state K δ).comp (unitTable δ).toLinearMap

theorem unit_token (δ : ℝ) (v : Leg) :
    unitTable δ (token ℝ v) =
      (v.2.1.val/2)^δ • MvPolynomial.X (v.2.2,(1/2:ℝ) • v.1) := by
  rw [unitTable,AlgHom.comp_apply,Mark.affine_token,Mark.encode_token]
  change ((1/2:ℝ) * v.2.1.val)^δ • MvPolynomial.X (v.2.2,(0:Point 2)+(1/2:ℝ) • v.1) = _
  rw [zero_add,one_div,mul_comm,← div_eq_mul_inv]

theorem unit_word (δ : ℝ) (v : Fin n → Leg) :
    unitTable δ (∏ i, token ℝ (v i)) = (∏ i, ((v i).2.1.val/2)^δ) •
      monic (fun i => (v i).2.2) (fun i => (1/2:ℝ) • (v i).1) := by
  rw [map_prod]
  simp only [unit_token,Finset.prod_smul,monic]

theorem half_inner {x : Point 2} (hz : x ≠ 0) (hr : QFTInfra.Foundation.radius x < 2) :
    (1/2:ℝ) • x ∈ Mobius.Inner 0 1 := by
  refine ⟨smul_ne_zero (by norm_num : (1/2:ℝ) ≠ 0) hz,?_⟩
  rw [sub_zero,Stress.Geometry.radius_smul (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [hr]

theorem half_injective {v : Fin n → Leg} (hi : Function.Injective fun i => (v i).1) :
    Function.Injective fun i => (1/2:ℝ) • (v i).1 :=
  (smul_right_injective _ (by norm_num : (1/2:ℝ) ≠ 0)).comp hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Polar
end
