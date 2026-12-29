module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Action
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Band

/-! The physical stress trace has degree six on each heated orbit.
An upper bound at one dilation and monotonicity of the spectral
density suffice for the comparison with the reference measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Filter MeasureTheory Set
open Equator.Rigid (Network)
open Equator.Rigid.Special.Axis (network_maximum)
open Equator.Rigid.Special.Axis.Transfer (Windows)
open Equator.Rigid.Special.Axis.Poisson (target)
open Equator.Law.Trace (energy quintic quintic_of_laplace)
open scoped Topology NNReal ENNReal

variable {P Q : FieldLaw 2} {G : ℝ → ℝ} {η : ℝ}
    {A : FieldLaw 2 → ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {N : ℝ → Network E}

theorem sixth (C : ℝ≥0) : quintic C = ENNReal.ofReal C • Equator.Rigid.Special.Axis.Spectral.weight 6 := by
  let m := volume.withDensity fun x : ℝ => ENNReal.ofReal (x ^ 5)
  have hs : ∀ᵐ x ∂m, x ∈ Ioi (0 : ℝ) := by
    unfold m
    rw [ae_withDensity_iff (by fun_prop)]
    refine .of_forall fun x hx => lt_of_not_ge fun h => hx ?_
    exact ENNReal.ofReal_of_nonpos (Odd.pow_nonpos (by decide : Odd 5) h)
  have he : Equator.Rigid.Special.Axis.Spectral.weight 6 = m := by
    rw [Equator.Rigid.Special.Axis.Spectral.weight,show (6:ℝ)-1 = (5:ℕ) by norm_num]
    simp only [Real.rpow_natCast]
    rw [← restrict_withDensity measurableSet_Ioi]
    exact Measure.restrict_eq_self_of_ae_mem hs
  rw [he,ENNReal.ofReal_coe_nnreal,Measure.coe_nnreal_smul]
  rfl

structure TraceWindow (A : FieldLaw 2 → ℝ) (Q : FieldLaw 2) (N : ℝ → Network E) where
  density : ℝ → ℝ
  vector : ℝ → (ℝ → ℝ) → E
  monotone : Monotone density
  integrable : ∀ r : ℝ, 0 < r → Integrable (fun x => Real.exp (-(r*x))) (energy density)
  value : ∀ r : ℝ, 0 < r →
    (∫ x, Real.exp (-(r*x)) ∂energy density) = (r^6)⁻¹ * A (action (Real.log r) Q)
  windows : Windows (energy density) N vector

theorem TraceWindow.reads (h : TraceWindow A Q N) (s : ℝ) :
    target 6 (1/2) (energy h.density) s = A (action s Q) := by
  have he : Real.exp (6*s) = Real.exp s ^ 6 := by simpa using Real.exp_natCast_mul 6 s
  rw [target,show (2:ℝ)*(1/2)=1 by norm_num,one_mul,h.value _ (Real.exp_pos _),
    Real.log_exp,he,mul_inv_cancel_left₀ (pow_ne_zero 6 (Real.exp_pos _).ne')]

theorem TraceWindow.constant (h : TraceWindow A Q N) (ho : Orbit P G η)
    (hQ : Q ∈ Infrared.cluster P G) (hm : ∀ s, A (action s Q) ≤ A Q) (t : ℝ) :
    A (action t Q) = A Q := by
  have hh := (quintic_of_laplace h.monotone hm h.integrable h.value).trans_eq (sixth _)
  have hzero := h.reads 0
  rw [ho.action_zero hQ] at hzero
  have hmajor (s : ℝ) : target 6 (1/2) (energy h.density) s ≤
      target 6 (1/2) (energy h.density) 0 := by
    rw [h.reads,hzero]
    exact hm s
  exact (h.reads t).symm.trans ((network_maximum (by norm_num : (0:ℝ) < 6)
    (by norm_num : (0:ℝ) < 1/2) hh hmajor h.windows.gram h.windows.local_support
    h.windows.approximants t).trans hzero)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
end
