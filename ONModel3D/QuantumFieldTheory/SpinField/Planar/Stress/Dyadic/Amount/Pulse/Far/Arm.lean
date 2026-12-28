module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Far.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Critical

/-! # The spin envelope for arbitrary exterior values -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Far

open MeasureTheory Filter ProbabilityTheory
open Critical NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

open Scaling.Equator.Window.Prediction (arm_envelope one_arm magnetic)
open Scaling.Thermal.Dose (arm arm_antitone arm_translate)

variable {ν : Grid.Law} {r s l : ℕ} {u : Site}

def Envelope (ν : Grid.Law) (A : ℝ) : Prop :=
  ∀ (r l : ℕ), 1 ≤ r → 2*l ≤ r → ∀ u ∈ box l, ∀ (j : Fin 2) (σ : SpinConfiguration 2),
    |gibbsAverage (box (r-1)) (field u j) σ| ≤ A * unit ν r

theorem envelope (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ A : ℝ, 0 < A ∧ Envelope ν A := by
  obtain ⟨D,hD,ha⟩ := arm_envelope hν (one_arm hν ht)
  have hD' := zero_lt_one.trans_le hD
  refine ⟨D*4,by positivity,fun r l hr hl u hu j σ => ?_⟩
  let t := r-1-l
  have ht' : t ≤ r := by unfold t; omega
  have hr' : (r:ℝ) ≤ 2 * ((t:ℝ)+1) := by
    exact_mod_cast (show r ≤ 2 * (t+1) by unfold t; omega)
  have hc : u ∈ move u (box t) := by
    simpa only [add_zero] using (mem_move u (0:Site)).mpr (Displacement.origin_mem t)
  have hsub := Shell.Arm.move_subset hu (show l+t ≤ r-1 by unfold t; omega)
  refine (Shell.Arm.single (hsub hc) j σ).trans ?_
  refine (arm_antitone NonGaussian.Threshold.betaChi_pos.le hsub hc).trans ?_
  rw [arm_translate]
  refine (ha t).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hD'.le
  have hrp : 0 < (r:ℝ) := by positivity
  have hx := NonGaussian.Threshold.boxSum_pos hν r
  unfold magnetic unit NonGaussian.Threshold.boxDensity
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine (div_le_div_of_nonneg_right (NonGaussian.Threshold.boxSum_mono hν ht')
    (by positivity)).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrp.le hr' 3) hx.le).trans ?_
  nlinarith only [mul_nonneg hx.le (by positivity : 0 ≤ ((t:ℝ)+1)^3)]

variable {A : ℝ}

theorem Envelope.difference (h : Envelope ν A) (hr : 1 ≤ r) (hl : 2*l ≤ r)
    (hu : u ∈ box l) (j : Fin 2) (σ : SpinConfiguration 2) :
    |gibbsAverage (box (r-1)) (field 0 j - field u j) σ| ≤ 2*A * unit ν r := by
  have h₀ := h r l hr hl 0 (Displacement.origin_mem l) j σ
  have h₁ := h r l hr hl u hu j σ
  have hb : IsBoundedObservable (field 0 j) := coordinate_bounded _ _
  have hc : IsBoundedObservable (field u j) := coordinate_bounded _ _
  let μ := updateLaw betaChi (box (r-1)) σ
  have he : gibbsAverage (box (r-1)) (field 0 j - field u j) σ =
      gibbsAverage (box (r-1)) (field 0 j) σ - gibbsAverage (box (r-1)) (field u j) σ :=
    integral_sub (hb.integrable μ) (hc.integrable μ)
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add h₀ h₁).trans_eq (by ring))

theorem Envelope.initial (h : Envelope ν A) (hr : 1 ≤ r) (hl : 2*l ≤ r)
    (hu : u ∈ box l) (j : Fin 2) : prediction (field 0 j - field u j) r ≤ 2*A * unit ν r := by
  have hb : IsBoundedObservable (field 0 j - field u j) :=
    (coordinate_bounded 0 j).sub (coordinate_bounded u j)
  rw [prediction_wall hb.1]
  have hi := (hb.gibbsAverage (box (r-1))).integrable (freeCube r)
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono hi.abs (integrable_const _) (h.difference hr hl hu j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Far
end
