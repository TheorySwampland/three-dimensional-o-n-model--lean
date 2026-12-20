module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Recovery.Joint

/-! A saturated monotone comparison recovers the joint law from
the projected marginal. The projection label may have either sign.
The only comparison used is for the selected pair of hidden axes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Face

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Activation (Record pr measurable_pr)
open Amplitude (Saturated square continuous_prediction prediction)
open Amplitude.Recovery

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {k : ℕ}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}

def AmplitudeOrder (i j : Fin N) (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) :
    Prop := ∀ {D : Finset Site} {H : C(Record i j,ℝ)} {F : Test D},
      (∀ U, 0 ≤ H U) → Monotone F → 0 ≤ gap i j β ν D H F

theorem AmplitudeOrder.abs_gap_le (h : AmplitudeOrder i j β ν) {D : Finset Site}
    (H : C(Record i j,ℝ)) {F : Test D} (hf : Monotone F) :
    |gap i j β ν D H F| ≤ ‖H‖ * gap i j β ν D 1 F := by
  have hu (x : Record i j) := H.norm_coe_le_norm x
  have ha : ∀ x, 0 ≤ (‖H‖ • (1 : C(Record i j,ℝ)) + H) x := by
    intro x
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,
      smul_eq_mul,mul_one]
    exact neg_le_iff_add_nonneg'.mp (abs_le.mp (show |H x| ≤ ‖H‖ from hu x)).1
  have hs : ∀ x, 0 ≤ (‖H‖ • (1 : C(Record i j,ℝ)) - H) x := by
    intro x
    simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,
      smul_eq_mul,mul_one]
    exact sub_nonneg.mpr ((le_abs_self _).trans (hu x))
  have hlo := h ha hf
  have hhi := h hs hf
  simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul] at hlo hhi
  exact abs_le.mpr ⟨by linarith only [hlo],sub_nonneg.mp hhi⟩

theorem AmplitudeOrder.limit_gap (h : AmplitudeOrder i j β ν) (hs : Saturated i j β ν)
    (H : C(Record i j,ℝ)) (p : Fin k → Site) :
    Tendsto (fun D => gap i j β ν D H (product D p)) atTop (𝓝 0) := by
  have ht := (tendsto_finsetSum Finset.univ (fun r _ => gap_site_one hs (p r))).const_mul ‖H‖
  rw [Finset.sum_const_zero,mul_zero] at ht
  refine squeeze_zero_norm (fun D => ?_) ht
  rw [Real.norm_eq_abs]
  refine (h.abs_gap_le H (product_monotone D p)).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have he := h (H := 1) (fun _ => zero_le_one) (complement_monotone D p)
  rw [map_sub,map_sum] at he
  exact sub_nonneg.mp he

theorem AmplitudeOrder.mixed (h : AmplitudeOrder i j β ν) (hs : Saturated i j β ν)
    (H : C(Record i j,ℝ)) (p : Fin k → Site) :
    Tendsto (fun D => ∫ U, H U * prediction β D (product D p) U ∂ν.toMeasure.map (pr i j))
      atTop (𝓝 (functional ν H (monomial p))) := by
  rw [functional_monomial]
  have ht := (h.limit_gap hs H p).add_const
    (∫ τ, H (pr i j τ) * ∏ r, (square i τ (p r)).val ∂ν.toMeasure)
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (Finset.univ.image p)] with D hD
  have hc : Continuous (fun U => H U * prediction β D (product D p) U) :=
    H.continuous.mul (continuous_prediction i j β (product D p).continuous)
  rw [gap_eq,integral_map (measurable_pr i j).aemeasurable hc.aestronglyMeasurable]
  simp only [product_window p hD,sub_add_cancel]

theorem AmplitudeOrder.joint_eq (hμ : AmplitudeOrder i j β μ) (hν : AmplitudeOrder i j β ν)
    (hsμ : Saturated i j β μ) (hsν : Saturated i j β ν)
    (hp : μ.toMeasure.map (pr i j) = ν.toMeasure.map (pr i j)) :
    μ.toMeasure.map (joint i j) = ν.toMeasure.map (joint i j) := by
  apply Measure.ext_of_integral_mul_boundedContinuousFunction
  intro H F
  have he : functional μ H.toContinuousMap = functional ν H.toContinuousMap := by
    apply sub_eq_zero.mp
    apply ext_of_monomials
    intro k p
    rw [sub_apply,sub_eq_zero]
    have ht := hμ.mixed hsμ H.toContinuousMap p
    rw [hp] at ht
    exact tendsto_nhds_unique ht (hν.mixed hsν H.toContinuousMap p)
  have hc : Continuous (fun p : Record i j × Values => H p.1 * F p.2) :=
    (H.continuous.comp continuous_fst).mul (F.continuous.comp continuous_snd)
  rw [integral_map (continuous_joint i j).aemeasurable hc.aestronglyMeasurable,
    integral_map (continuous_joint i j).aemeasurable hc.aestronglyMeasurable]
  exact DFunLike.congr_fun he F.toContinuousMap

end Face

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
