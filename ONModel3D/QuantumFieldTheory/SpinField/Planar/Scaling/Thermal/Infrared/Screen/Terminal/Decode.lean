module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Terminal
import ONModel3D.StatisticalMechanics.Cylinder.Frame.Normal
import Mathlib.Tactic.Linarith

/-! Normalize the two noisy coordinates separately at each site.
The direction at zero has a fixed Borel choice. Both coordinates
pay their standard second moment in the error estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen

open Critical NonGaussian Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report StatisticalMechanics UniqueCFT.Entropy
open White.Predict (Coord vector)
open StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.Cylinder.Frame (unit recover)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

private theorem radial (u : Spin 2) (z : SpinSpace 2) {a : ℝ} (ha : 0 < a) :
    ‖(unit (a • u.val + z)).val - u.val‖ ≤ 2 * (1 + ‖z‖^2) / a := by
  let v := a • u.val + z
  have hn (w : Spin 2) : ‖w.val‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
  have he : ‖a • (unit v).val - v‖ ≤ ‖z‖ := by
    calc
      _ = ‖a • (unit v).val - ‖v‖ • (unit v).val‖ := by rw [recover]
      _ = |a - ‖v‖| := by rw [← sub_smul,norm_smul,hn,mul_one,Real.norm_eq_abs]
      _ = |‖a • u.val‖ - ‖v‖| := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,hn,mul_one]
      _ ≤ ‖a • u.val - v‖ := abs_norm_sub_norm_le _ _
      _ = ‖z‖ := by simp only [v,sub_add_cancel_left,norm_neg]
  rw [le_div_iff₀ ha,mul_comm,← norm_smul_of_nonneg ha.le,smul_sub]
  refine (norm_sub_le_norm_sub_add_norm_sub _ v _).trans ?_
  rw [show v - a • u.val = z from add_sub_cancel_left ..]
  nlinarith only [he,sq_nonneg (‖z‖ - 1),sq_nonneg ‖z‖]

private def pair {I : Type} (i : I) (z : Gaussian.Table (I × Fin 2)) : SpinSpace 2 :=
  WithLp.toLp 2 fun j => z (i,j)

private theorem pair_cost {I : Type} [Fintype I] (i : I) :
    Integrable (fun z => 1 + ‖pair i z‖^2) (Gaussian.law (I × Fin 2)) ∧
    (∫ z, 1 + ‖pair i z‖^2 ∂Gaussian.law (I × Fin 2)) = 3 := by
  have hi (j : Fin 2) : Integrable (fun z => (z (i,j))^2) (Gaussian.law (I × Fin 2)) :=
    Heat.integrable_noise_sq (i,j)
  have he (j : Fin 2) : (∫ z, (z (i,j))^2 ∂Gaussian.law (I × Fin 2)) = 1 :=
    Heat.integral_noise_sq (i,j)
  have hn (z : Gaussian.Table (I × Fin 2)) : ‖pair i z‖^2 = (z (i,0))^2 + (z (i,1))^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ j : Fin 2, z (i,j)^2) = _
    rw [Fin.sum_univ_two]
  simp only [hn]
  have hi₂ : Integrable (fun z => (z (i,0))^2 + (z (i,1))^2) (Gaussian.law (I × Fin 2)) :=
    (hi 0).add (hi 1)
  refine ⟨(integrable_const _).add hi₂,?_⟩
  rw [integral_add (integrable_const _) hi₂,integral_const,
    probReal_univ,one_smul,integral_add (hi 0) (hi 1),he,he]
  norm_num

theorem decode {X s : ℝ} (hx : 0 < X) (hs : 1 ≤ s) (W : Finset Site) :
    let Y := Ramp.flat W s
    ∃ D : Gaussian.Table (Coord Y) → Pattern 2 W, Measurable D ∧ ∀ (σ : Ω) (i : ↥W),
      (∫ z, ‖(D (vector X Y σ + z) i).val - (σ i.val).val‖ ∂Gaussian.law (Coord Y)) ≤
        8 * Real.sqrt X / s := by
  intro Y
  refine ⟨fun z i => unit (pair i z),Measurable.of_eval fun i => ?_,fun σ i => ?_⟩
  · have hp : Continuous fun z : Gaussian.Table (Coord Y) => pair i z :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => continuous_apply (i,j))
    exact (Cylinder.Frame.measurable_unit 2).comp hp.measurable
  have hs' : 0 < s := by linarith
  let a := s / Real.sqrt X
  have ha : 0 < a := div_pos hs' (Real.sqrt_pos.mpr hx)
  have hv (z : Gaussian.Table (Coord Y)) :
      pair i (vector X Y σ + z) = a • (σ i.val).val + pair i z := by
    ext j
    change Real.sqrt (s^2 / X) * (σ i.val).val j + z (i,j) =
      a * (σ i.val).val j + z (i,j)
    rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hs'.le]
  have hi := pair_cost (I := ↥Y.support) i
  change (∫ z, ‖(unit (pair i (vector X Y σ + z))).val - (σ i.val).val‖ ∂Gaussian.law (Coord Y)) ≤ _
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    ((hi.1.const_mul 2).div_const a) (.of_forall fun z => ?_)).trans ?_
  · dsimp only
    rw [hv]
    exact radial _ _ ha
  rw [integral_div,integral_const_mul,hi.2]
  unfold a
  rw [div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
    (Real.sqrt_nonneg X)) hs'.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen
end
