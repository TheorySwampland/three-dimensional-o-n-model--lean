module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Amplitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Ground
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Kernel

/-! The leading vector of the centered pair is its energy projection.
In unit norm it has a positive scalar three-point coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary

open QuantumFieldTheory.SpinField Filter MeasureTheory QFTInfra.Foundation
open Critical Planar.Scaling Planar.Scaling.Thermal
open Critical.Interaction hiding radius
open Dose.Leg (Magnetic Geometry)
open Dose.Neutral.Dipole
open Planar.Stress Planar.Stress.Insertion.Radial Planar.Stress.Geometry
open scoped Topology InnerProductSpace
open Infrared

variable {Q : FieldLaw 2} {Δ d : ℝ} {μ : Crossing.Spectrum}
    {r : Bond.Radial Q Δ μ} {y : Magnetic r.K Δ}
    (h : Visible r d y) (hg : Geometry r.K Δ)

include h

theorem Visible.energy : 1 < d ∧ d < 11/4 := by
  constructor
  · linarith only [h.lower,r.lower]
  linarith only [h.upper.trans_le (min_le_right ..)]

theorem Visible.nonzero : y ≠ 0 := by
  intro hz
  have hp := h.profile.positive
  rw [hz,inner_zero_right] at hp
  exact lt_irrefl _ hp

include hg

theorem Visible.floor : Channel.Floor r.K Δ d :=
  fun _ ht hu _ hp => h.profile.cutoff hg ht hu hp

/-- Project the strong radial limit at its own energy. The projection
of every term of the rescaled net is the same vector. -/
theorem Visible.cut : Energy.cut hg.conformal hg.bounded d (base r.K Δ) = y := by
  let F := Energy.cut hg.conformal hg.bounded d
  have he : Eigen (magneticExtension r.K) Δ d (F (base r.K Δ)) :=
    Channel.project_eigen hg (one_pos.trans h.energy.1) fun _ hp =>
      Dose.Sphere.Power.Leading.below hg.conformal hg.bounded h.profile hp
  have hs : F y = y := by
    let _ : CompleteSpace ↥(Band (magneticExtension r.K) Δ d) :=
      (Infrared.Spin.closed_band hg.conformal hg.bounded d).completeSpace_coe
    exact Submodule.starProjection_eq_self_iff.mpr h.profile.eigen.band
  have hl := (F.continuous.tendsto y).comp h.profile.limit
  rw [hs] at hl
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hl ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hu : UnitRadius t := ⟨ht.1,ht.2.le⟩
  dsimp only [Function.comp_apply,F]
  rw [map_smul,Channel.project_flow hg d hu,he t hu,
    inv_smul_smul₀ (Real.rpow_pos_of_pos ht.1 d).ne']

theorem Visible.ground :
    Channel.ground hg d = ((1/2:ℝ)^d)⁻¹ • y := by
  rw [Channel.ground,shot_axis (by norm_num) (by norm_num),← base,h.cut hg]

theorem Visible.neutral : y ∈ Dose.Leg.Insert.neutral r.K Δ := by
  have hn := Wedge.Ground.neutral hg d
  rw [h.ground hg] at hn
  simpa only [smul_inv_smul₀ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<1/2) d).ne']
    using (Dose.Leg.Insert.neutral r.K Δ).smul_mem ((1/2:ℝ)^d) hn

theorem Visible.coefficient : ⟪y,base r.K Δ⟫_ℝ = ‖y‖^2 := by
  have hv := Energy.cut_perp hg.conformal hg.bounded d (base r.K Δ) y h.profile.eigen.band
  rwa [inner_sub_right,h.cut hg,sub_eq_zero,real_inner_self_eq_norm_sq] at hv

/-- The dot-product trace is the sum of the two real colors, so its
coefficient in this one-component normalization is twice the norm. -/
theorem Visible.trace {p : Config 2 2} (hp : Good p) :
    ⟪‖y‖⁻¹ • y,plain r.K Δ p⟫_ℝ = 2 * ‖y‖ * radius (p 0-p 1)^(d-2*Δ) := by
  have hz := vacuum_orthogonal r hg h.profile.eigen (one_pos.trans h.energy.1)
  have he := h.pair hg h.profile.eigen le_rfl hp
  have hpair : ![p 0,p 1] = p := by funext i; fin_cases i <;> rfl
  rw [pairAt,traceAt,inner_sub_right,hz,sub_zero,real_inner_smul_right,
    Fin.sum_univ_two,hpair,h.coefficient hg] at he
  have ht := radius_pos (sub_ne_zero.mpr (hp.1.ne (by decide : (0:Fin 2) ≠ 1)))
  have hn := norm_pos_iff.mpr h.nonzero
  have hr := Real.rpow_pos_of_pos ht (2*Δ)
  rw [plain,real_inner_smul_left,Real.rpow_sub ht]
  field_simp
  linarith only [he]

/-- The scalar pairing against two equal real colors has coefficient
`‖y‖` for the unit eigenvector, with no choice of sign left. -/
theorem Visible.coupling (ho : OrthogonalLaw (Q.map (fun ω => r.unit.val • ω))) :
    let ε := ‖y‖⁻¹ • y
    ‖ε‖ = 1 ∧ ε ∈ Dose.Leg.Insert.neutral r.K Δ ∧ Eigen (magneticExtension r.K) Δ d ε ∧
      ⟪ε,vacuum r.K Δ⟫_ℝ = 0 ∧ 0 < ‖y‖ ∧ ⟪ε,base r.K Δ⟫_ℝ = ‖y‖ ∧
      Wedge.DipoleLaw r.K Δ d ε := by
  intro ε
  have he : Eigen (magneticExtension r.K) Δ d ε := by
    intro t ht
    unfold ε
    rw [map_smul,h.profile.eigen t ht,smul_comm]
  have hn : ε ∈ Dose.Leg.Insert.neutral r.K Δ := (Dose.Leg.Insert.neutral r.K Δ).smul_mem _ (h.neutral hg)
  have hp := norm_pos_iff.mpr h.nonzero
  have hb : ⟪ε,base r.K Δ⟫_ℝ = ‖y‖ := by
    unfold ε
    rw [real_inner_smul_left,h.coefficient hg,sq,inv_mul_cancel_left₀ hp.ne']
  refine ⟨norm_smul_inv_norm h.nonzero,hn,he,
    vacuum_orthogonal r hg he (one_pos.trans h.energy.1),hp,hb,?_⟩
  intro v w hv
  have hh : ⟪ε,plain r.K Δ ![v,w]⟫_ℝ = 2 * ‖y‖ * radius (v-w)^(d-2*Δ) :=
    h.trace hg hv
  rw [plain,inner_add_right,← Wedge.Kernel.two_color r ho hg hn hv] at hh
  rw [hb]
  linarith only [hh]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary
end
