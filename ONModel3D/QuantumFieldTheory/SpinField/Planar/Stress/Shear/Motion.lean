module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Generator
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Module

/-! Taking derivatives of the normalized diameters by changing their
direction or width recovers the rotation and dilation generators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace Shear

open Insertion.Radial (Space Good state state_smooth inner_state spin conformal_spin)
open Angle (Regular Isotropic Antipodal)
open Insertion

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ r : ℝ}

private theorem motion (x v : Point 2) (r t : ℝ) :
    endpoints r (x + t • v) = endpoints r x + t • endpoints r v := by
  funext i
  fin_cases i <;> simp [endpoints] <;> module

theorem shellState_gradient (hc : G.IsConformal (fun _ => Δ))
    (hr : 0 < r) (hr' : r < 1) (x : Point 2) (hx : radius x = 1) (v : Point 2) :
    fderiv ℝ (shellState G Δ r) x v = shellGradient G Δ r x (endpoints r v) := by
  apply (Radial.through ((shellState_regular hc hr hr' x hx).differentiableAt (by simp)) v).unique
  rw [shellGradient_apply]
  simp only [shellState, motion]
  refine HasDerivAt.fun_sum fun i _ => ?_
  exact (Radial.through (Radial.state_deriv hc ![i, i] (endpoints_good hr hr' x hx)).differentiableAt
    (endpoints r v)).const_smul (r ^ (2 * Δ))

private theorem rotation_vector (r : ℝ) (x : Point 2) (i j : Fin 3) :
    endpoints r (x j • Angle.e i - x i • Angle.e j) =
      Radial.angular (endpoints r x) i j := by
  funext k
  fin_cases k <;> simp [endpoints, Radial.angular, Angle.e] <;> module

theorem shell_twist (hc : G.IsConformal (fun _ => Δ))
    (hr : 0 < r) (hr' : r < 1) (x : Point 2) (hx : radius x = 1) (i j : Fin 3) :
    Angle.twist i j (shellState G Δ r) x =
      ∑ k : Fin 2, r ^ (2 * Δ) • Radial.M G Δ ![k, k] (endpoints r x) i j := by
  rw [Angle.twist, shellState_gradient hc hr hr' x hx, rotation_vector, shellGradient_apply]
  rfl

private theorem endpoints_scale (r : ℝ) (x : Point 2) :
    endpoints r x = r • endpoints 1 x := by
  funext i
  fin_cases i <;> simp [endpoints]

private theorem endpoints_deriv (r : ℝ) (x : Point 2) :
    HasDerivAt (fun t => endpoints t x) (endpoints 1 x) r := by
  have h := (hasDerivAt_id' r).smul_const (endpoints 1 x)
  rw [one_smul] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => endpoints_scale t x)

private theorem scaled_leg (hc : G.IsConformal (fun _ => Δ))
    (hr : 0 < r) (hr' : r < 1) (x : Point 2) (hx : radius x = 1) (i : Fin 2) :
    HasDerivAt (fun t => t ^ (2 * Δ) • state G Δ ![i, i] (endpoints t x))
      (r⁻¹ • (r ^ (2 * Δ) • Radial.D G Δ ![i, i] (endpoints r x))) r := by
  have hp := Real.hasDerivAt_rpow_const (p := 2 * Δ) (Or.inl hr.ne')
  have he := Radial.state_deriv hc ![i, i] (endpoints_good hr hr' x hx)
  have hs := he.comp_hasDerivAt r (f := fun t => endpoints t x) (endpoints_deriv r x)
  have h := hp.smul hs
  refine h.congr_deriv ?_
  have hv : fderiv ℝ (state G Δ ![i, i]) (endpoints r x) (endpoints r x) =
      r • fderiv ℝ (state G Δ ![i, i]) (endpoints r x) (endpoints 1 x) := by
    rw [← map_smul, ← endpoints_scale]
  rw [Radial.D, hv, Real.rpow_sub hr, Real.rpow_one]
  simp only [Function.comp_apply, smul_add]
  congr 1
  · rw [smul_comm r⁻¹ (r ^ (2 * Δ)), inv_smul_smul₀ hr.ne']
  · rw [smul_smul, smul_smul]
    congr 1
    norm_num
    ring

theorem shellState_derivative (hc : G.IsConformal (fun _ => Δ))
    (hr : 0 < r) (hr' : r < 1) (x : Point 2) (hx : radius x = 1) :
    HasDerivAt (fun t => shellState G Δ t x) (r⁻¹ • shellD G Δ r x) r := by
  rw [shellD_eq, Finset.smul_sum]
  exact HasDerivAt.fun_sum fun i _ => scaled_leg hc hr hr' x hx i

theorem shellD_deriv (hc : G.IsConformal (fun _ => Δ))
    (hr : 0 < r) (hr' : r < 1) (x : Point 2) (hx : radius x = 1) :
    shellD G Δ r x = r • deriv (fun t => shellState G Δ t x) r := by
  rw [(shellState_derivative hc hr hr' x hx).deriv, smul_inv_smul₀ hr.ne']

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
