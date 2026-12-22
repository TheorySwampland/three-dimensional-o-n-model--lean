module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Profile.Bound

/-! The two types of label obey the same subquadratic bound on every fixed finite set of inner scales. The multiplicative constant is independent of its depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Profile

open Filter MeasureTheory Budget Threshold Qualification
open Critical (Spacing pointDecayConstant pointDecayConstant_pos)
open NearLeg (width width_pos)
open Relative (duration duration_pos)
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Spacing → SpinConfiguration 2 → Field 2}
    {η ρ ε γ C U p A : ℝ} {j v k : ℕ}

structure Bounds (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ γ C : ℝ) (v j : ℕ) : Prop where
  depth : j ≤ v
  magnetic : axial ν (2^(v-j)) ≤ C * (2:ℝ)^(γ*j) * axial ν (2^v)
  charged : width ν ρ (v-j) ≤ C * (2:ℝ)^(γ*j) * amplitude ν (2^v)

theorem bounds (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) (hη : 0 < η) (hη' : η < 1/8) :
    ∃ ρ C : ℝ, 5/2-η < ρ ∧ ρ < 3 ∧ 0 < C ∧
      ∀ k : ℕ, ∀ᶠ v in atTop, Selected ν η v → ∀ j ≤ k, Bounds ν ρ (gain η) C v j := by
  let σ := 5/2-η
  have hl : 3/2 < σ := by unfold σ; linarith only [hη']
  have hu : σ < 3 := by unfold σ; linarith only [hη]
  have hs : 0 ≤ σ := by linarith only [hl]
  obtain ⟨P,hP,hsteps,_⟩ := records_of_vanishing hν hF hW
  obtain ⟨C,hC,hreg⟩ := (Qualification.free hν hP hs hu).2 hsteps (1+η) (by positivity)
    (by unfold σ; linarith only [hη])
  obtain ⟨r,hr,hr',U,hU,ht⟩ := Layer.fast_of_wick hν hF hW hl hu hC (half_pos hη)
  obtain ⟨A,hA,ha⟩ := axial_lower hν
  refine ⟨r,max (pointDecayConstant/A) U,hr,hr',hU.trans_le (le_max_right ..),fun k => ?_⟩
  filter_upwards [hreg,eventually_ge_atTop k,eventually_ge_atTop 3,
    (eventually_all_finset (Finset.Iic k)).mpr fun j _ => ht j] with v hv hk h₃ hfast sel j hj
  have hjv := hj.trans hk
  refine ⟨hjv,(sel.magnetic hν hη.le hjv hA (ha v h₃ (sel.weak hη.le))).trans ?_,
    (sel.smoothed hν hjv hU (hfast j (Finset.mem_Iic.mpr hj) (hv sel))).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..)
      (by positivity)) (axial_pos hν _).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..)
    (by positivity)) (amplitude_pos hν _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Profile
end
