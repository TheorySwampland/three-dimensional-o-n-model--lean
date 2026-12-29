module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree

/-! Adding arbitrary outer initial letters to a local report changes
the prediction by an exponentially small quantity in mean square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation

open MeasureTheory Filter NonGaussian Stress.Fixed
open Recovery Recovery.Layer.Band Recovery.Layer.Band.Tree
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Gap.Report (Test)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem relax {A H : Type} [Fintype A] [Fintype H]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace H] {q : Measure (Site → H)}
    {r n : ℕ} {K : Site → Word H r → Law A} {δ ε : ℝ}
    (h : Visits ν q id K n δ) (hle : δ ≤ ε) : Visits ν q id K n ε := by
  intro N hn
  obtain ⟨c,L,Q,hq,hs⟩ := h N hn
  refine ⟨c,L,Q,hq,?_⟩
  filter_upwards [hs] with i hi
  exact fun v hv => (hi v hv).trans hle

theorem prediction (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
      ∀ {A H : Type} [Fintype A] [Fintype H] [MeasurableSpace A] [MeasurableSpace H]
        [StandardBorelSpace A] [StandardBorelSpace H] [Nonempty A] [Nonempty H]
        {q : Measure (Site → H)} [IsProbabilityMeasure q] {r k m n N : ℕ}
        {K : Site → Word H r → Law A} {B : ℝ} {f : Word H k → ℝ},
        k ≤ combine m r → m ≤ n → n ≤ N → (m+16 ≤ n → Visits ν q id K n δ) →
        Test f B →
        let μ := pair K q
        let F := f ∘ word k Prod.fst
        (∫ e, |(μ[F | MeasurableSpace.comap (remote r n N) inferInstance]) e -
            (μ[F | MeasurableSpace.comap (word n Prod.snd) inferInstance]) e|^2 ∂μ) ≤
          (C * (1+(n:ℝ)) * Real.exp (-(c*((n:ℝ)-m))) * B)^2 := by
  obtain ⟨δ,C,c,hδ,hC,hc,h⟩ := separation hν ht
  refine ⟨δ,Real.sqrt (2*C),c/2,hδ,by positivity,half_pos hc,?_⟩
  intro A H _ _ _ _ _ _ _ _ q _ r k m n N K B f hk hm hn hv hf
  exact Tail.exponential (word_measurable k measurable_fst) (measurable_remote r n N)
    (word_measurable n measurable_snd) (comap_measurable (remote r n N)).fst.comap_le
    hf hC (h hk hm hn hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation
