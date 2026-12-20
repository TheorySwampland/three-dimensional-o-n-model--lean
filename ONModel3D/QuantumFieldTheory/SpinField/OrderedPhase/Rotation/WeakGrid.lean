module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.WeakDensity
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.WeakOrder
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius

/-! The step approximation to the displacement density is bounded by
B/‖z‖, including cells touching the origin up to a null set. Weak
compactness with an integrable weight gives one subsequence for every
continuous compactly supported displacement test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Rotation

open Critical (RealTest)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

open Spectral (weightVolume weightVolume_ac volume_ac_weightVolume
  exists_weak_density ae_le_of_weak_limit ae_ge_of_weak_limit)

variable {K : Site → ℝ} {B : ℝ}

theorem norm_le_grid (r : Scale) (z : Point 2) :
    ‖z‖ * r.val ≤ 1 + dist (index r z) 0 := by
  have hs : ‖snap r z‖ = r.val⁻¹ * ‖index r z‖ := by
    rw [snap,samplePoint_eq_latticePoint]
    exact Critical.norm_sample_site (Spectral.spacing r) (index r z)
  have h := norm_sub_le (snap r z) (snap r z - z)
  rw [sub_sub_cancel,hs] at h
  rw [dist_zero_right]
  calc
    _ ≤ (r.val⁻¹ * ‖index r z‖ + r.val⁻¹) * r.val :=
      mul_le_mul_of_nonneg_right (h.trans (add_le_add_right (snap_near r z) _)) r.property.le
    _ = _ := by rw [add_mul,mul_right_comm,inv_mul_cancel₀ r.property.ne',one_mul,add_comm]

theorem weighted_grid_bound (hK : ∀ x, |K x| ≤ B / (1 + dist x 0)) (r : Scale) (z : Point 2) :
    ‖‖z‖ * gridKernel K r z‖ ≤ B := by
  rw [gridKernel,norm_mul,norm_mul,Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg r.property.le,Real.norm_eq_abs,← mul_assoc,mul_comm]
  exact (mul_le_mul_of_nonneg_left (norm_le_grid r z) (abs_nonneg _)).trans
    ((le_div_iff₀ (by positivity)).mp (hK _))

theorem grid_bound (hK : ∀ x, |K x| ≤ B / (1 + dist x 0)) (r : Scale) :
    ∀ᵐ z ∂volume, ‖gridKernel K r z‖ ≤ B / ‖z‖ := by
  filter_upwards [Critical.ae_frequency_pos] with z hz
  rw [le_div_iff₀ hz,mul_comm]
  simpa only [norm_mul,Real.norm_of_nonneg hz.le] using weighted_grid_bound hK r z

def displacementTest (F : Point 2 → ℝ) (z : Point 2) : ℝ := ‖z‖ * (1 + ‖z‖)^2 * F z

theorem integral_displacementTest (u F : Point 2 → ℝ) :
    (∫ z, u z * displacementTest F z ∂weightVolume) = ∫ z, u z / ‖z‖ * F z := by
  rw [Spectral.weightVolume,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [Critical.ae_frequency_pos] with z hz
  rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul,displacementTest]
  have hp : 0 < 1 + ‖z‖ := by positivity
  field_simp

theorem exists_grid_limit (K : Site → ℝ) (hK : ∀ x, |K x| ≤ B / (1 + dist x 0))
    (R : ℕ → Scale) :
    ∃ (k : ℕ → ℕ) (C : Point 2 → ℝ), StrictMono k ∧ AEStronglyMeasurable C volume ∧
      (∀ᵐ z ∂volume, ‖C z‖ ≤ B / ‖z‖) ∧
      ∀ F : Point 2 → ℝ, Continuous F → HasCompactSupport F →
        Tendsto (fun j => ∫ z, gridKernel K (R (k j)) z * F z) atTop (𝓝 (∫ z, C z * F z)) := by
  let v (n : ℕ) (z : Point 2) : ℝ := ‖z‖ * gridKernel K (R n) z
  have hm (n) : AEStronglyMeasurable (v n) weightVolume :=
    (continuous_norm.measurable.mul (measurable_gridKernel K (R n))).aestronglyMeasurable
  have hb (n) : ∀ᵐ z ∂weightVolume, ‖v n z‖ ≤ B :=
    Eventually.of_forall (weighted_grid_bound hK (R n))
  obtain ⟨k,u,hk,hu,hw⟩ := exists_weak_density B hm hb
  refine ⟨k,fun z => u z / ‖z‖,hk,(hu.aestronglyMeasurable.mono_ac volume_ac_weightVolume).div₀
    continuous_norm.aestronglyMeasurable,?_,?_⟩
  · have h₁ : (fun _ => -B) ≤ᵐ[weightVolume] u :=
      ae_le_of_weak_limit (l := fun _ _ => -B) (fun j => hm (k j)) (fun j => hb (k j))
        hu hw (integrable_const _) (Eventually.of_forall fun _ => tendsto_const_nhds)
        (Eventually.of_forall fun z => Eventually.of_forall fun j =>
          neg_le_of_abs_le (weighted_grid_bound hK (R (k j)) z))
    have h₂ : u ≤ᵐ[weightVolume] fun _ => B :=
      ae_ge_of_weak_limit (l := fun _ _ => B) (fun j => hm (k j)) (fun j => hb (k j))
        hu hw (integrable_const _) (Eventually.of_forall fun _ => tendsto_const_nhds)
        (Eventually.of_forall fun z => Eventually.of_forall fun j =>
          le_of_abs_le (weighted_grid_bound hK (R (k j)) z))
    apply volume_ac_weightVolume.ae_le
    filter_upwards [h₁,h₂] with z hl hh
    rw [norm_div,Real.norm_of_nonneg (norm_nonneg _),Real.norm_eq_abs]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨hl,hh⟩) (norm_nonneg _)
  · intro F hF hc
    have hct : Continuous (displacementTest F) := by unfold displacementTest; fun_prop
    have hco : HasCompactSupport (displacementTest F) :=
      hc.mul_left (f := fun z => ‖z‖ * (1 + ‖z‖)^2)
    have ht := hw _ (hct.memLp_of_hasCompactSupport hco)
    simp only [integral_displacementTest] at ht
    refine ht.congr fun j => integral_congr_ae ?_
    filter_upwards [Critical.ae_frequency_pos] with z hz
    rw [show v (k j) z = ‖z‖ * gridKernel K (R (k j)) z from rfl,
      mul_div_cancel_left₀ _ hz.ne']

end Rotation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
