module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Charge.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Charge.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Power
import Mathlib.Tactic.Linarith

/-! The finite cutoff is taken on the entire physical Hilbert
space, viewed as a real space. Orthogonality to this band
implies the required decay at every positive radius below one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered

open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (expect Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion conjugate mem_conjugate)
open Thermal.Dose.Transport.Physical
open Real (exp log)
open Set
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω x y z : H}
    {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {K m : H →L[ℂ] H} {r d : ℝ}

open Selection.Threshold (band level_le_band)
local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

theorem symmetric (h : Heated M D P C K m) : (K.restrictScalars ℝ).toLinearMap.IsSymmetric := by
  intro x y
  change (⟪K x,y⟫_ℂ).re = (⟪x,K y⟫_ℂ).re
  rw [← K.adjoint_inner_right,h.adjoint]

theorem band_dim (h : Heated M D P C K m) (N : ℝ) :
    FiniteDimensional ℝ (band (K.restrictScalars ℝ) N) :=
  band_finite (symmetric h) h.compact N

theorem orthogonal (h : Heated M D P C K m) {a b : ℝ}
    (hx : K x = exp (-a) • x) (hy : K y = exp (-b) • y) (hab : a ≠ b) :
    ⟪x,y⟫_ℝ = 0 := by
  have he : ⟪K x,y⟫_ℝ = ⟪x,K y⟫_ℝ := symmetric h x y
  rw [hx,hy,real_inner_smul_left,real_inner_smul_right,← sub_eq_zero,← sub_mul] at he
  exact (mul_eq_zero.mp he).resolve_left fun ha =>
    hab (neg_injective (Real.exp_injective (sub_eq_zero.mp ha)))

theorem radial_bound (S : Stage M D P Ω J C l p)
    (h : Heated M D P C (unitRadial J l p) m) (hr : r ∈ Ioc (0:ℝ) 1)
    (hx : x ∈ (band ((unitRadial J l p).restrictScalars ℝ) d)ᗮ) :
    ‖radial J l p r x‖ ≤ r^d * ‖x‖ := by
  obtain ⟨f,hf,hs⟩ := h.resolve x
  have hf' (e : ℝ) : unitRadial J l p (f e) = exp (-e) • f e :=
    (hf e).trans (Complex.coe_smul _ _)
  have hz (e : ℝ) (he : e ≤ d) : f e = 0 := by
    have hm : f e ∈ Selection.Threshold.level ((unitRadial J l p).restrictScalars ℝ) e :=
      Module.End.mem_eigenspace_iff.mpr (hf' e)
    have hi : HasSum (fun b => ⟪f e,f b⟫_ℝ) ⟪f e,x⟫_ℝ := (innerSL ℝ (f e)).hasSum hs
    have ho : ⟪f e,x⟫_ℝ = 0 := hx _ (level_le_band he hm)
    rw [hi.unique (hasSum_single e (fun b hb => orthogonal h (hf' e) (hf' b) hb.symm))] at ho
    exact inner_self_eq_zero.mp ho
  let w (e : ℝ) := radial J l p r (f e)
  have hv (e : ℝ) : w e = r ^ e • f e := S.heats.radial_power (hf' e) hr
  have hw (e : ℝ) : unitRadial J l p (w e) = (exp (-e) : ℂ) • w e := by
    rw [hv,← Complex.coe_smul,map_smul,hf,smul_comm]
  have hb (e : ℝ) : ‖w e‖ ≤ r ^ d * ‖f e‖ := by
    rw [hv,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le e)]
    rcases le_total e d with he|he
    · rw [hz e he,norm_zero,mul_zero,mul_zero]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 he) (norm_nonneg _)
  have h₁ : HasSum w (radial J l p r x) := (radial J l p r).hasSum hs
  have hh := Real.rpow_nonneg hr.1.le d
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hh (norm_nonneg _))).mp ?_
  refine le_of_tendsto_of_tendsto (h₁.norm.pow 2) ((hs.norm.const_mul (r ^ d)).pow 2)
    (.of_forall fun t => ?_)
  change ‖∑ e ∈ t, w e‖ ^ 2 ≤ (r ^ d * ‖∑ e ∈ t, f e‖) ^ 2
  rw [h.norm_sum hw,mul_pow,h.norm_sum hf,Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ =>
    (pow_le_pow_left₀ (norm_nonneg _) (hb e) 2).trans_eq (mul_pow _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered
end
