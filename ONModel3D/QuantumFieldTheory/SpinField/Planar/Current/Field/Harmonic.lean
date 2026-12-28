module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Torus

/-! Mixed Ward identity and one-site field response on the full lattice.
The mass and derivative are obtained from the same periodic exhaustion,
with absolute convergence following from transverse domination. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field

open Filter MeasureTheory NonGaussian Threshold StatisticalMechanics
open StatisticalMechanics.Susceptibility hiding boxSum
open PhaseDiagram.Threshold (Side Cube project)
open PhaseDiagram (integral_periodLaw extendPeriod)
open FixedCenter.Large.Response (tilt mean_level integral_fieldLaw_eq_mean)
open Stiffness.Slab (fieldKernel torusKernel)
open Average.Rotor (X Y continuous_X continuous_Y)
open Critical.Activation (fieldState)
open scoped Topology

variable {h : ℝ}

def state (h : ℝ) := ExternalField.selectedState 2 betaChi (ExternalField.unit 0) h

/-- The mixed transverse correlation ⟨sin(2θ₀) sin θₓ⟩. -/
def mixed (h : ℝ) (x : Site) : ℝ :=
  2 * ∫ σ, X 0 σ * Y 0 σ * Y x σ ∂(state h).toMeasure

/-- The covariance of cos(2θ₀) with the field coordinate at x. -/
def response (h : ℝ) (x : Site) : ℝ :=
  (∫ σ, second 0 σ * X x σ ∂(state h).toMeasure) - harmonic h * magnet h

theorem state_limit (hh : 0 < h) :
    Tendsto (fun L : Side => fieldState betaChi (project L) (N := 2) 0 h) atTop (𝓝 (state h)) :=
  Kernel.tendsto_cube (by decide) betaChi_pos hh

theorem reading_limit (hh : 0 < h) (x : Site) (F : Spin 2 → Spin 2 → ℝ)
    (hF : Continuous fun σ : SpinConfiguration 2 => F (σ 0) (σ x)) :
    Tendsto (fun L : Side => LeeYang.mean (tilt betaChi (project L) 0 h)
        (fun σ => F (σ 0) (σ (project L x)))) atTop
      (𝓝 (∫ σ, F (σ 0) (σ x) ∂(state h).toMeasure)) := by
  have hc := ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_, hF⟩ : C(SpinConfiguration 2,ℝ))
  refine ((hc.tendsto _).comp (state_limit hh)).congr fun L => ?_
  change (∫ σ, F (σ 0) (σ x) ∂(fieldState betaChi (project L) 0 h).toMeasure) = _
  rw [fieldState, integral_periodLaw _ _ hF, integral_fieldLaw_eq_mean]
  simp only [extendPeriod,map_zero]

theorem mixed_limit (hh : 0 < h) (x : Site) :
    Tendsto (fun L : Side => periodicMixed L h (project L x)) atTop (𝓝 (mixed h x)) :=
  (reading_limit hh x (fun a b => a.val 0 * a.val 1 * b.val 1)
    (((continuous_X 0).mul (continuous_Y 0)).mul (continuous_Y x))).const_mul 2

theorem response_limit (hh : 0 < h) (x : Site) :
    Tendsto (fun L : Side => periodicResponse L h (project L x)) atTop (𝓝 (response h x)) := by
  have ht := reading_limit hh x (fun a b => (a.val 0 * a.val 0 - a.val 1 * a.val 1) * b.val 0)
    (by
      have hc := (continuous_second (0 : Site)).fun_mul (continuous_X x)
      rw [second,Probe.charge_pair] at hc
      exact hc)
  unfold response
  rw [second,Probe.charge_pair]
  refine (ht.sub ((harmonic_limit hh).mul
    (Kernel.tendsto_magnetization (N := 2) (i := 0) (by decide) betaChi_pos hh 0))).congr
    fun L => ?_
  rw [periodicResponse, LeeYang.covariance, second_mean, show X (project L x) = fun σ => (σ (project L x)).val 0 from rfl, mean_level,
    second, Probe.charge_pair]
  rfl

theorem row_bounds (hh : 0 < h) (x : Site) :
    0 ≤ response h x ∧ response h x ≤ mixed h x ∧
    mixed h x ≤ 2 * fieldKernel (N := 2) betaChi 0 1 h x :=
  ⟨ge_of_tendsto' (response_limit hh x) (fun _ => periodic_nonneg hh.le _),
   le_of_tendsto_of_tendsto' (response_limit hh x) (mixed_limit hh x)
    (fun _ => periodic_le_mixed hh.le _),
   le_of_tendsto_of_tendsto' (mixed_limit hh x)
    ((Kernel.tendsto_torus (by decide) betaChi_pos hh x).const_mul 2)
    (fun _ => periodic_mixed_le _ _)⟩

theorem mixed_sum (hh : 0 < h) :
    Summable (mixed h) ∧ Tendsto (fun L : Side => ∑ z, periodicMixed L h z) atTop
      (𝓝 (∑' x, mixed h x)) := by
  refine Kernel.sum_limit (N := 2) (i := 0) (j := 1) (by decide) (by decide) betaChi_pos hh
    (F := fun L => periodicMixed L h) (C := 2) (d := 0) (mixed_limit hh)
    (Eventually.of_forall fun L z => ?_)
  rw [abs_of_nonneg ((periodic_nonneg hh.le z).trans (periodic_le_mixed hh.le z)),pow_zero,mul_one]
  exact (periodic_mixed_le h z).trans (mul_le_mul_of_nonneg_left
    (Kernel.torus_le_sqrt (by decide) betaChi_pos.le h z) zero_le_two)

theorem response_sum (hh : 0 < h) :
    Summable (response h) ∧ Tendsto (fun L : Side => ∑ z, periodicResponse L h z) atTop
      (𝓝 (∑' x, response h x)) := by
  refine Kernel.sum_limit (N := 2) (i := 0) (j := 1) (by decide) (by decide) betaChi_pos hh
    (F := fun L => periodicResponse L h) (C := 2) (d := 0) (response_limit hh)
    (Eventually.of_forall fun L z => ?_)
  rw [abs_of_nonneg (periodic_nonneg hh.le z),pow_zero,mul_one]
  exact ((periodic_le_mixed hh.le z).trans (periodic_mixed_le h z)).trans
    (mul_le_mul_of_nonneg_left (Kernel.torus_le_sqrt (by decide) betaChi_pos.le h z) zero_le_two)

theorem mixed_ward (hh : 0 < h) : h * (∑' x, mixed h x) = 2 * harmonic h :=
  tendsto_nhds_unique ((mixed_sum hh).2.const_mul h)
    (((harmonic_limit hh).const_mul 2).congr fun L => (periodic_ward L hh.le).symm)

theorem response_bound (hh : 0 < h) :
    0 ≤ h * (∑' x, response h x) ∧ h * (∑' x, response h x) ≤ 2 * harmonic h := by
  rw [← mixed_ward hh]
  exact ⟨mul_nonneg hh.le (tsum_nonneg fun x => (row_bounds hh x).1),
    mul_le_mul_of_nonneg_left ((response_sum hh).1.tsum_le_tsum
      (fun x => (row_bounds hh x).2.1) (mixed_sum hh).1) hh.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field
end
