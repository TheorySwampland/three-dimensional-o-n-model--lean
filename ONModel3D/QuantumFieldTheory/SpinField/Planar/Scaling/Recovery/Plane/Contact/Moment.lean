module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Distance.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Truncate
import Mathlib.Tactic.Linarith

/-! The same truncation controls all events in both observed records.
Only the moment under the product sampling law is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact

open MeasureTheory Set Filter
open Block.Compact (Joint Moment truncate_one)

variable {Ω : Type} {A B : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K : Ω × Ω → ℝ} {C T : ℝ}

theorem event_cost (ha : A ≤ m) (hb : B ≤ m)
    (hk : Joint μ A B K) (hc : Moment μ K C) (ht : 0 < T)
    {S : Set (Ω × Ω)} (hs : MeasurableSet[A.prod B] S) :
    μ.real ((fun ω => (ω,ω)) ⁻¹' S) ≤ T^2 * (μ.prod μ).real S + C / T := by
  let F := S.indicator (fun _ => (1:ℝ))
  have hf : ∀ q, F q ∈ Icc (0:ℝ) 1 := by
    intro q
    by_cases h : q ∈ S <;> simp [F,h]
  have hp : A.prod B ≤ m.prod m :=
    sup_le_sup (MeasurableSpace.comap_mono ha) (MeasurableSpace.comap_mono hb)
  have hm := hp S hs
  have hu : Integrable F (μ.prod μ) := (integrable_const (1:ℝ)).indicator hm
  have hw : Integrable (fun q => K q * F q) (μ.prod μ) := by
    refine (hk.integrable.indicator hm).congr (Eventually.of_forall fun q => ?_)
    by_cases h : q ∈ S <;> simp [F,h]
  have h₁ : (∫ q, K q * F q ∂μ.prod μ) ≤
      ∫ q, T^2 * F q + K q ^ (3/2 : ℝ) / T ∂μ.prod μ := by
    apply integral_mono hw ((hu.const_mul _).add (hc.1.div_const T))
    intro q
    change K q * F q ≤ T^2 * F q + K q ^ (3/2 : ℝ) / T
    by_cases h : q ∈ S
    · simp only [F,Set.indicator_of_mem h,mul_one]
      rw [← sub_le_iff_le_add',le_div_iff₀' ht]
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (min_le_right _ _) _) ht.le).trans
        (truncate_one T (hk.nonneg q))
    simp only [F,Set.indicator_of_notMem h,mul_zero,zero_add]
    exact div_nonneg (Real.rpow_nonneg (hk.nonneg q) _) ht.le

  have h₂ : (∫ q, F q ∂μ.prod μ) = (μ.prod μ).real S := by
    rw [show F = S.indicator (fun _ => (1 : ℝ)) from rfl,integral_indicator hm]
    simp
  have h₃ : (∫ ω, F (ω,ω) ∂μ) = μ.real ((fun ω => (ω,ω)) ⁻¹' S) := by
    have he : (fun ω => F (ω,ω)) =
        ((fun ω => (ω,ω)) ⁻¹' S).indicator (fun _ => (1:ℝ)) := by
      funext ω
      by_cases h : (ω,ω) ∈ S <;> simp [F,h]
    have hpre : MeasurableSet ((fun ω => (ω,ω)) ⁻¹' S) :=
      hm.preimage (measurable_id.prodMk measurable_id)
    rw [he,integral_indicator hpre]
    simp
  rw [integral_add (hu.const_mul _) (hc.1.div_const T),integral_const_mul,
    integral_div,h₂] at h₁
  rw [← h₃,hk.test F (measurable_const.indicator hs) hf]
  exact h₁.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hc.2 ht.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact
end
