module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Replica
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Variation

/-! A change of the private kernel in finitely many rows costs one
likelihood ratio per changed row. Neither the alphabet of the report
nor the total number of rows enters the factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory NonGaussian
open Real (exp)
open UniqueCFT.Report (Law)

namespace Physical

variable {I B : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] [∀ i, MeasurableSpace (A i)] [MeasurableSpace B]
    {K K' : Ordered I A B} {S : Finset I} {c : ℝ}

omit [∀ i, MeasurableSpace (A i)] [MeasurableSpace B] in
theorem joint (h : ∀ i b w, (K.kernel i b w).mass (w i) ≤
    (if i ∈ S then exp c else 1) * (K'.kernel i b w).mass (w i))
    (b : B) (w : ∀ i, A i) :
    (K.law b).mass w ≤ exp (c*S.card) * (K'.law b).mass w := by
  have he := prod_le_prod₀ (s := univ) (fun i _ => ((K.kernel i b w).positive (w i)).le)
    (fun i _ => h i b w)
  rw [prod_mul_distrib,← prod_filter,prod_const] at he
  have hs : univ.filter (fun i => i ∈ S) = S := by ext; simp
  rw [hs,← Real.exp_mul_natCast] at he
  exact he

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ μ' : Measure (B × ((i : I) → A i))} {π : SpinConfiguration 2 → B}

theorem deviation (hk : Sample ν π K μ) (hk' : Sample ν π K' μ')
    (h : ∀ i b w, (K.kernel i b w).mass (w i) ≤
      (if i ∈ S then exp c else 1) * (K'.kernel i b w).mass (w i))
    {f : B × ((i : I) → A i) → ℝ} (hf : Bounded f) :
    (∫ x, f x ∂μ) ≤ exp (c*S.card) * ∫ x, f x ∂μ' := by
  rw [hk.mean f hf,hk'.mean f hf,← integral_const_mul]
  have hb {g : B → ℝ} (h : Bounded g) : Bounded (fun σ => g (π σ)) :=
    ⟨h.measurable.comp hk.measurable,fun _ => h.lower _,fun _ => h.upper _⟩
  refine integral_mono ((hb (hk.bounded hf)).integrable ν.toMeasure)
    (((hb (hk'.bounded hf)).integrable ν.toMeasure).const_mul _) ?_
  intro σ
  change (K.law (π σ)).mean (fun w => f (π σ,w)) ≤
    exp (c*S.card) * (K'.law (π σ)).mean (fun w => f (π σ,w))
  rw [Law.mean,Law.mean,mul_sum]
  exact sum_le_sum fun w _ =>
    (mul_le_mul_of_nonneg_right (joint h _ w) (hf.lower _)).trans_eq (mul_assoc ..)

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
