module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Decay.Envelope

/-! Absolute integrability and chart covariance for the
analytic words with no exterior cutoff. A pole outside a chart
can be assigned any value compatible with measurability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay

open Filter MeasureTheory Real Set Cloud
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal
open Critical Stress.Fixed
open Mixed (Symbol Table)

variable {m : ℕ} {δ M : ℝ} {z : Config 2 m} {f : Point 2 → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ} {u : Ultrafilter ℕ}
    {X : ℕ → Observable} (A : Table u ν t X) (v : Fin m → Symbol)

theorem packet_second (h : Hollow δ M z f) (n : ℕ) :
    Second (points n) (second A.β (expense A v δ M n) n) (packet A v z (ratio f)) := by
  have hc : ∀ᵐ x ∂points n, x ∈ clear z n :=
    (points_ac n).ae_le (clear_full h.injective n)
  refine h.moment A.exponent (basePrice_pos A h.size.1 v) (unitPrice_pos A h.size.1)
    (W := external A v z) ?_ (fun _ ha => external_bound A v ha)
  rw [← Measure.restrict_eq_self_of_ae_mem hc]
  exact ((external_continuous A v z n).aestronglyMeasurable (clear_open z n).measurableSet).mul
    (Finset.measurable_prod _ fun i _ =>
      h.measurable_ratio.comp (measurable_pi_apply i)).aestronglyMeasurable

theorem packet_integrable (h : Hollow δ M z f) (n : ℕ) :
    Integrable (packet (n := n) A v z f) :=
  integrable (fun x => ratio_product f x (external A v z x)) (packet_second A v h n).2.1

theorem coefficient_eq (z : Config 2 m) (f : Point 2 → ℝ) (n : ℕ) :
    coefficient A v z f n =
      (∫ x, packet A v z (ratio f) x ∂points n) / n.factorial :=
  congrArg (· / (n.factorial:ℝ)) (transfer (fun x => ratio_product f x (external A v z x))).symm

theorem value_summable (h : Hollow δ M z f) : Summable (coefficient A v z f) := by
  refine (summable (basePrice A δ v) (unitPrice A δ * M) A.β).of_norm_bounded fun n => ?_
  rw [coefficient_eq]
  exact coefficient_bound (mul_pos (basePrice_pos A h.size.1 v)
    (pow_pos (mul_pos (unitPrice_pos A h.size.1) h.positive) _)) (packet_second A v h n)

variable {g : Point 2 → Point 2} {k f' : Point 2 → ℝ} {d δ' M' : ℝ}

theorem value_scales (hc : Paired A d g k) (hv : Cloud.rank v ≤ 2) (h : Cloud.Chart g k)
    (hz : ∀ i, 0 < k (z i)) (hf : ∀ y, 0 < k y → f' (g y) = k y ^ (-d) * f y)
    (h₀ : Hollow δ M z f) (h₁ : Hollow δ' M' (g ∘ z) f') :
    value A v z f = Cloud.scales d k v z * value A v (g ∘ z) f' := by
  unfold value
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have he := clean_eq A v h₀.injective f n
  have he' := clean_eq A v h₁.injective f' n
  have hi := (packet_integrable A v h₀ n).congr he.symm
  have hj := (packet_integrable A v h₁ n).congr he'.symm
  have hv' := h.family (hj.const_mul (Cloud.scales d k v z)) hi
    (fun _ hx => clean_scales A v hc hv h hz hf hx)
  simp only [Cloud.coefficient,← integral_congr_ae he,← integral_congr_ae he']
  rw [← hv',integral_const_mul,mul_div_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay
end
