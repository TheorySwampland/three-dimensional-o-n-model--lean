module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Weight
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Density
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Result
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A power bound of a spherical two-point function bounds the energy
measures of the scalar and of its transverse derivative by powers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence

open MeasureTheory Set Filter Real QFTInfra.Foundation
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Pair (axisPoint)
open NonGaussian.Harmonic.Spectrum (Law Radial energy place mixing)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (packetEnergyFourierKernel)
open scoped Topology

variable {σ : Measure EnergyPoint} {P : Point 2 → ℝ} {m : Measure ℝ} {A q : ℝ}

theorem shell_cap [SFinite m] (hn : ∀ᵐ x ∂m, 0 ≤ x)
    (hi : ∀ r > (0:ℝ), Integrable (fun x => exp (-(r*x))) m)
    (hb : ∀ r > (0:ℝ), laplace m r ≤ A * r^(1-q)) :
    shell m ≤ ENNReal.ofReal (exp 1 * A) • Spectral.weight q := by
  have hA : 0 ≤ A := by
    have h₁ := hb 1 one_pos
    rw [one_rpow,mul_one] at h₁
    exact (integral_nonneg fun _ => (exp_pos _).le).trans h₁
  have hs : ∀ᵐ x ∂shell m, x ∈ Ioi (0:ℝ) := shell_energy hn
  rw [← Measure.restrict_eq_self_of_ae_mem hs,density,restrict_withDensity measurableSet_Ioi,
    Spectral.weight,← withDensity_smul _ (Spectral.measurable_power q)]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy' := mem_Ioi.mp hy
  have hp := inv_pos.mpr hy'
  rw [Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_mul (by positivity)]
  refine (mass_below hy' (hi _ hp)).trans (ENNReal.ofReal_le_ofReal ?_)
  refine (mul_le_mul_of_nonneg_left (hb _ hp) (exp_pos 1).le).trans_eq ?_
  rw [inv_rpow hy'.le,← rpow_neg hy'.le,neg_sub,mul_assoc]

theorem axis_laplace (h : Law P σ) {r : ℝ} (hr : 0 < r) :
    laplace (σ.map Prod.fst) r = P (axisPoint r) := by
  have hz : place r 0 = axisPoint r := by
    rw [place,map_zero,add_zero]
    ext i
    fin_cases i <;> simp [axisPoint,Critical.Rotation.axis]
  have hh := h.represent r hr 0
  rw [hz] at hh
  rw [laplace,integral_map measurable_fst.aemeasurable (by fun_prop)]
  have he : (∫ z, packetEnergyFourierKernel r 0 z ∂σ) = ((∫ z : EnergyPoint, exp (-(r*z.1)) ∂σ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp [packetEnergyFourierKernel]
  rw [he] at hh
  exact Complex.ofReal_injective hh

theorem energy_cap (h : Law P σ) (ho : Radial P) (hq : 0 < q)
    (hb : ∀ r > (0:ℝ), P (axisPoint r) ≤ A * r^(-q)) :
    σ.map Prod.fst ≤ ENNReal.ofReal (exp 1 * A) • Spectral.weight q := by
  have hread (r : ℝ) (hr : 0 < r) := axis_laplace h hr
  have hz : Tendsto (fun r => P (axisPoint r)) atTop (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ => A * r^(-q)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hq).const_mul A
    refine squeeze_zero' ?_ ((eventually_gt_atTop 0).mono fun r hr => hb r hr) ht
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [← hread r hr]
    exact integral_nonneg fun _ => (exp_pos _).le
  have hm := h.mixture ho hz
  have := hm.locallyFinite
  have he : σ.map Prod.fst = shell (mixing σ) := by
    refine laplace_ext ?_ ((shell_energy hm.nonneg).mono fun _ hx => hx.le) ?_
      (shell_damp one_pos (hm.integrable 1 one_pos)) fun r hr => ?_
    · exact (ae_map_iff measurable_fst.aemeasurable measurableSet_Ici).mpr (energy h.cone)
    · exact (integrable_map_measure (by fun_prop) measurable_fst.aemeasurable).mpr (h.integrable one_pos)
    · rw [hread r hr,laplace_shell hr,hm.axis r hr]
      rfl
  rw [he]
  refine shell_cap hm.nonneg (fun r hr => hm.integrable r hr) fun r hr => ?_
  have hv : laplace (mixing σ) r = P (axisPoint r) * r := ((eq_div_iff hr.ne').mp (hm.axis r hr)).symm
  rw [hv]
  refine (mul_le_mul_of_nonneg_right (hb r hr) hr.le).trans_eq ?_
  rw [mul_assoc,← rpow_add_one hr.ne',neg_add_eq_sub]

theorem column_cap [SFinite σ] (h : Law P σ) (ho : Radial P) (hp : ∀ᵐ z ∂σ, 0 < z.1)
    (hb : ∀ r > (0:ℝ), P (axisPoint r) ≤ A * r^(-q)) (i : Fin 2) :
    (column σ i).map Prod.fst ≤ ENNReal.ofReal (exp 1 * (2^(1+q) * A)) • Spectral.weight (q+2) := by
  let τ := σ.map Prod.fst
  have hτ : ∀ᵐ x ∂τ, 0 < x := (ae_map_iff measurable_fst.aemeasurable measurableSet_Ioi).mpr hp
  have hread (r : ℝ) (hr : 0 < r) : Integrable (fun x => exp (-(r*x))) (heat τ) ∧
      laplace (heat τ) r = ∫ z, z.1 * exp (-(r*z.1)) ∂σ := by
    have hm : Integrable (fun x => x * exp (-(r*x))) τ :=
      (integrable_map_measure (by fun_prop) measurable_fst.aemeasurable).mpr
        ((energy_moment h hr 1).congr (.of_forall fun z =>
          congrArg (· * exp (-(r*z.1))) (pow_one z.1)))
    have he : ∀ᵐ x ∂τ, (ENNReal.ofReal x).toReal • exp (-(r*x)) = x * exp (-(r*x)) := by
      filter_upwards [hτ] with x hx
      rw [ENNReal.toReal_ofReal hx.le,smul_eq_mul]
    constructor
    · rw [heat,integrable_withDensity_iff_integrable_smul' ENNReal.measurable_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      exact hm.congr (he.mono fun _ hx => hx.symm)
    · rw [laplace,heat,integral_withDensity_eq_integral_toReal_smul ENNReal.measurable_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top),integral_congr_ae he]
      exact integral_map measurable_fst.aemeasurable (by fun_prop)
  have : SFinite (heat τ) := by unfold heat τ; infer_instance
  rw [marginal h ho hp i]
  refine shell_cap ?_ (fun r hr => (hread r hr).1) fun r hr => ?_
  · exact (withDensity_absolutelyContinuous _ _).ae_le (hτ.mono fun _ hx => hx.le)
  have hr' := half_pos hr
  have hl : (∫ z, z.1 * exp (-(r*z.1)) ∂σ) ≤ 2/r * P (axisPoint (r/2)) := by
    rw [← axis_laplace h hr',laplace,integral_map measurable_fst.aemeasurable (by fun_prop),
      ← integral_const_mul]
    refine integral_mono_of_nonneg ?_ ((h.integrable hr').const_mul _) ?_
    · filter_upwards [hp] with z hz
      have := hz.le
      positivity
    filter_upwards [hp] with z hz
    have h₁ : r/2*z.1 ≤ exp (r/2*z.1) := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
    have h₂ : exp (-(r*z.1)) = exp (-(r/2*z.1)) * exp (-(r/2*z.1)) := by rw [← exp_add]; ring_nf
    have h₃ : r/2*z.1 * exp (-(r/2*z.1)) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le).trans_eq ?_
      rw [← exp_add,add_neg_cancel,exp_zero]
    rw [h₂]
    calc
      _ = 2/r * ((r/2*z.1 * exp (-(r/2*z.1))) * exp (-(r/2*z.1))) := by field_simp
      _ ≤ 2/r * (1 * exp (-(r/2*z.1))) := by gcongr
      _ = _ := by rw [one_mul]
  rw [(hread r hr).2]
  refine hl.trans ((mul_le_mul_of_nonneg_left (hb _ hr') (by positivity)).trans_eq ?_)
  rw [show 1-(q+2) = -q-1 by ring,div_rpow hr.le two_pos.le,rpow_sub_one hr.ne',rpow_neg two_pos.le,
    rpow_add two_pos,rpow_one]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence
