module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.TransverseLimit
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.TransverseMean
import ONModel3D.StatisticalMechanics.Stiffness.Joint.Calculus

/-! The two-point limit of the current on divergence-free tests. The smooth curl is
replaced by the lattice curl, whose table is conserved. On such tables the twist
kernel acts as the response coefficient, which leaves a white noise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped Topology

variable {N : ℕ+} {β ρ : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

namespace Transverse

/-- On the lattice curl the twist form differs from `ρ` times the inner product by
a vanishing amount. -/
theorem tendsto_twistPair_sub (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (hρ : HasResponse β ν T T ρ) {h u : Fin 3 → RealTest} (hh : Compact h) (hu : Compact u) :
    Tendsto (fun r : Scale =>
      twistPair β ν T (weight r (latticeCurl r h) (compact_latticeCurl hh r)) (weight r u hu) -
        ρ * weightPair (weight r (latticeCurl r h) (compact_latticeCurl hh r)) (weight r u hu))
      atTop (𝓝 0) := by
  have hc := tendsto_latticeCurl h
  have h0 (i : Fin 3) : Tendsto (fun _ : Scale => sampleNorm (u i - u i)) atTop (𝓝 0) := by
    simp only [sub_self, map_zero]
    exact tendsto_const_nhds
  obtain ⟨K, hK⟩ := exists_total_bound (compact_latticeCurl hh) hc
  obtain ⟨L, hL⟩ := exists_total_bound (v := fun _ => u) (fun _ => hu) h0
  have hs := (tendsto_slopeTotal (compact_latticeCurl hh) hc).add
    (tendsto_slopeTotal (v := fun _ => u) (fun _ => hu) h0)
  rw [add_zero] at hs
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (2 * (|K| + |L| + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨M, hM, H⟩ := exists_form_bound hβ hν hT hρ hδ
  have hm := hs.const_mul M
  rw [mul_zero] at hm
  filter_upwards [hK, hL, hm.eventually (gt_mem_nhds (half_pos hε))] with r h1 h2 h3
  rw [dist_zero_right, Real.norm_eq_abs]
  refine (H _ (weight r u hu) (isConserved_latticeCurl r hh)).trans_lt ?_
  have h4 : δ * (total (weight r (latticeCurl r h) (compact_latticeCurl hh r)) +
      total (weight r u hu)) ≤ ε / 2 := by
    have h5 := add_le_add (h1.trans (le_abs_self K)) (h2.trans (le_abs_self L))
    refine (mul_le_mul_of_nonneg_left (h5.trans (le_add_of_nonneg_right zero_le_one))
      hδ.le).trans_eq ?_
    dsimp only [δ]
    field_simp
  linarith only [h3, h4]

/-- Replacing the smooth curl by the lattice curl does not change the limit. -/
theorem tendsto_mean_sub (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    {h u : Fin 3 → RealTest} (hh : Compact h) (hu : Compact u) :
    Tendsto (fun r : Scale => ∫ σ, currentField β T r (latticeCurl r h - curl h) σ *
      currentField β T r u σ ∂ν.toMeasure) atTop (𝓝 0) := by
  have hd (r : Scale) : Compact (latticeCurl r h - curl h) := fun i =>
    compact_sub (compact_latticeCurl hh r i) (compact_curl hh i)
  have ht : Tendsto (fun r => total (weight r (latticeCurl r h - curl h) (hd r))) atTop
      (𝓝 0) := by
    have hs := (tendsto_finsetSum Finset.univ fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
      (tendsto_latticeCurl h i).mul (tendsto_latticeCurl h i)).const_mul (9 * sampleConstant)
    simp only [mul_zero, Finset.sum_const_zero] at hs
    refine squeeze_zero' (.of_forall fun r => Finset.sum_nonneg fun i _ => mass_nonneg _) ?_ hs
    filter_upwards [eventually_one_le] with r hr
    exact total_le hr (hd r)
  have hw : Tendsto (fun r => total (weight r u hu)) atTop (𝓝 (dot u u)) := by
    simp only [total_eq]
    exact tendsto_weightPair hu hu
  have hb := ((ht.const_mul (β * ‖T‖ ^ 2)).sqrt).mul ((hw.const_mul (β * ‖T‖ ^ 2)).sqrt)
  rw [mul_zero, Real.sqrt_zero, zero_mul] at hb
  refine squeeze_zero_norm (fun r => ?_) hb
  refine (Twist.abs_integral_mul_le (continuous_currentField r _)
    (continuous_currentField r u)).trans ?_
  exact mul_le_mul (Real.sqrt_le_sqrt (integral_currentField_sq_le hβ hν hT r (hd r)))
    (Real.sqrt_le_sqrt (integral_currentField_sq_le hβ hν hT r hu)) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)

end Transverse

open Transverse

/-- On curls the current has the covariance of a white noise whose coefficient is the
contact coefficient minus the response coefficient. -/
theorem tendsto_transverse (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (hρ : HasResponse β ν T T ρ) (h u : Fin 3 → RealTest) (hh : Compact h) (hu : Compact u) :
    Tendsto (fun r : Scale => ∫ σ, currentField β T r (curl h) σ * currentField β T r u σ
      ∂ν.toMeasure) atTop (𝓝 ((Ward.contact β ν T T 0 - ρ) * dot (curl h) u)) := by
  have h1 := tendsto_weightPair_family (compact_latticeCurl hh) (tendsto_latticeCurl h)
    (compact_curl hh) hu
  have h2 := ((h1.const_mul (Ward.contact β ν T T 0 - ρ)).sub
    (tendsto_twistPair_sub hβ hν hT hρ hh hu)).sub (tendsto_mean_sub hβ hν hT hh hu)
  rw [sub_zero, sub_zero] at h2
  refine h2.congr fun r => ?_
  have hi {F G : SpinConfiguration N → ℝ} (hF : Continuous F) (hG : Continuous G) :
      Integrable (fun σ => F σ * G σ) ν.toMeasure := Twist.integrable (hF.mul hG)
  have h3 : (∫ σ, currentField β T r (latticeCurl r h - curl h) σ * currentField β T r u σ
      ∂ν.toMeasure) = (∫ σ, currentField β T r (latticeCurl r h) σ * currentField β T r u σ
        ∂ν.toMeasure) - ∫ σ, currentField β T r (curl h) σ * currentField β T r u σ
          ∂ν.toMeasure := by
    rw [← integral_sub (hi (continuous_currentField r _) (continuous_currentField r u))
      (hi (continuous_currentField r _) (continuous_currentField r u))]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    dsimp only
    rw [← currentLinear_apply, map_sub, sub_mul]
    rfl
  rw [h3, integral_currentField_mul hβ hν r (compact_latticeCurl hh r) hu]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
