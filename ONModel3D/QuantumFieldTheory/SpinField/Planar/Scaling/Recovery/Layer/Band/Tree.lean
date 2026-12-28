module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Markov
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Tail.Exponential

/-! Spatial tail of reverse prediction after any positive number
of private block updates. A visit approximates an initial finite
marginal and controls the error in a single free reference box.
Neither the alphabet nor the number of moves enters the constants. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree

open MeasureTheory ProbabilityTheory NonGaussian Stress.Fixed
open UniqueCFT.Report (Law)
open Letter (Word)
open Gap.Report (Test)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem tail (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
      ∀ {E A H : Type} [MeasurableSpace E] [Fintype A] [Fintype H]
        [MeasurableSpace A] [MeasurableSpace H] [StandardBorelSpace A] [StandardBorelSpace H]
        [Nonempty A] [Nonempty H] {μ : Measure E} [IsProbabilityMeasure μ]
        {a : E → Site → H} {z : E → Site → A} {r k m n : ℕ} {K : Site → Word H r → Law A},
        k ≤ combine m r → m ≤ n → Measurable a → Measurable z → Linked μ a z K →
        (m+16 ≤ n → Visits ν μ a K n δ) →
        ∀ {B : ℝ} {f : Word H k → ℝ}, Test f B →
          (∫ e, |(μ[f ∘ word k a | MeasurableSpace.comap z inferInstance]) e -
            (μ[f ∘ word k a | MeasurableSpace.comap (word n z) inferInstance]) e|^2 ∂μ) ≤
            (C * (1+(n:ℝ)) * Real.exp (-(c*((n:ℝ)-m))) * B)^2 := by
  obtain ⟨δ,C,c,hδ,hC,hc,h⟩ := separation hν ht
  refine ⟨δ,Real.sqrt (2*C),c/2,hδ,by positivity,half_pos hc,?_⟩
  intro E A H _ _ _ _ _ _ _ _ _ μ _ a z r k m n K hk hm ha hz hl hv B f hf
  have hw := measurable_window (A := A) (box n)
  exact Tail.exponential (word_measurable k ha) hz (word_measurable n hz)
    (hw.comp (comap_measurable z)).comap_le hf hC (h hk hm ha hz hl hv)

theorem terminal (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
      ∀ {E A : Type} [MeasurableSpace E] [Fintype A] [MeasurableSpace A]
        [StandardBorelSpace A] [Nonempty A] {μ : Measure E} [IsProbabilityMeasure μ]
        {x : ℕ → E → Site → A} {r k t n : ℕ} {K : Site → Word A r → Law A},
        (∀ i, Measurable (x i)) → (∀ i, Follows μ (x 0) (x i) (x (i+1)) K) →
        radius k (extent r t) ≤ n →
        (radius k (extent r t)+16 ≤ n → Visits ν μ (x 0) (power K t) n δ) →
        ∀ {B : ℝ} {f : Word A k → ℝ}, Test f B →
          (∫ e, |(μ[f ∘ word k (x 0) | MeasurableSpace.comap (x (t+1)) inferInstance]) e -
            (μ[f ∘ word k (x 0) | MeasurableSpace.comap (word n (x (t+1))) inferInstance]) e|^2 ∂μ) ≤
            (C * (1+(n:ℝ)) * Real.exp (-(c*((n:ℝ)-radius k (extent r t)))) * B)^2 := by
  obtain ⟨δ,C,c,hδ,hC,hc,h⟩ := tail hν ht
  refine ⟨δ,C,c,hδ,hC,hc,?_⟩
  intro E A _ _ _ _ _ μ _ x r k t n K hm hl hn hv B f hf
  exact h (radius_cover k (extent r t)) hn (hm 0) (hm (t+1)) (chain K hm hl t) hv hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree
end
