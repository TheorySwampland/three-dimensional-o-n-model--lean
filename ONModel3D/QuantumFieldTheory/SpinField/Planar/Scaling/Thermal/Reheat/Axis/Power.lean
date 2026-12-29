module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Network
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Band
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Weight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a supporting power, the heated axial spectrum satisfies the same
network maximum principle as the critical spectrum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Set MeasureTheory Filter Real
open Critical NonGaussian
open Equator.Rigid (axialSpectrum laplace line Network shell shell_energy)
open Equator.Rigid.Special.Axis (density mass_below network_maximum)
open Equator.Rigid.Special.Axis.Poisson (target)
open Equator.Rigid.Special.Axis.Spectral (measurable_power)
open Equator.Rigid.Special.Axis.Transfer (Windows)
open scoped ENNReal

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C q : ℝ}

private theorem spectral_cap (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η)
    (hc : 0 < c) (hC : 0 < C) (hQ : Q ∈ family S) (hy : 0 < line Q 1)
    (hm : ∀ r > (0 : ℝ), line Q r ≤ line Q 1 * r ^ (-q)) :
    axialSpectrum Q ≤ ENNReal.ofReal (exp 1 * line Q 1) • Equator.Rigid.Special.Axis.Spectral.weight q := by
  obtain ⟨m, hmass, hshell⟩ := shells hS hg hη hc hC hQ
  let : IsLocallyFiniteMeasure m := hmass.locallyFinite
  have hs : ∀ᵐ x ∂shell m, x ∈ Ioi (0 : ℝ) := shell_energy hmass.nonneg
  rw [hshell, ← Measure.restrict_eq_self_of_ae_mem hs, density, restrict_withDensity measurableSet_Ioi,
    Equator.Rigid.Special.Axis.Spectral.weight, ← withDensity_smul _ (measurable_power q)]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy'
  have hp := mem_Ioi.mp hy'
  have hi := inv_pos.mpr hp
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  refine (mass_below hp (hmass.integrable _ hi)).trans (ENNReal.ofReal_le_ofReal ?_)
  have ha : laplace m y⁻¹ = line Q y⁻¹ * y⁻¹ :=
    ((eq_div_iff hi.ne').mp (hmass.axis _ hi)).symm
  rw [ha]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hm _ hi) hi.le)
    (exp_pos 1).le).trans_eq ?_
  rw [inv_rpow hp.le, ← rpow_neg hp.le, neg_neg, rpow_sub hp, rpow_one, div_eq_mul_inv]
  ring

theorem magnetic_power {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Y : ℝ → (ℝ → ℝ) → E} {N : ℝ → Network E}
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hQ : Q ∈ family S) (hq : 0 < q) (hy : 0 < line Q 1)
    (hm : ∀ r > (0 : ℝ), line Q r ≤ line Q 1 * r ^ (-q))
    (hW : Windows (axialSpectrum Q) N Y) :
    ∀ r > (0 : ℝ), line Q r = line Q 1 * r ^ (-q) := by
  have htarget (s : ℝ) : target q (1 / 2) (axialSpectrum Q) s = exp (q*s) * line Q (exp s) := by
    rw [target, show (2 : ℝ) * (1/2) = 1 by norm_num, one_mul,
      ← (physical hS hg hη hc hC hQ).reads _ (exp_pos s)]
    rfl
  have hzero : target q (1 / 2) (axialSpectrum Q) 0 = line Q 1 := by
    simp only [htarget, mul_zero, exp_zero, one_mul]
  have hmajor (s : ℝ) : target q (1 / 2) (axialSpectrum Q) s ≤
      target q (1 / 2) (axialSpectrum Q) 0 := by
    rw [hzero, htarget]
    refine (mul_le_mul_of_nonneg_left (hm _ (exp_pos _)) (exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← exp_mul, mul_neg, mul_comm s q, exp_neg, mul_inv_cancel₀ (exp_pos _).ne',
      mul_one]
  have hconstant := network_maximum hq (half_pos one_pos)
    (spectral_cap hS hg hη hc hC hQ hy hm) hmajor hW.gram hW.local_support hW.approximants
  intro r hr
  have he := hconstant (log r)
  rw [hzero, htarget, exp_log hr, mul_comm q _, exp_mul, exp_log hr] at he
  rw [← he, rpow_neg hr.le, mul_comm (r^q), mul_assoc, mul_inv_cancel₀ (rpow_pos_of_pos hr _).ne',
    mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
end
