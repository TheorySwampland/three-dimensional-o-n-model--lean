module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Stationary

/-! Spatial localization for functions on the terminal letter law.
It suffices to know the finite adjoint identities at each step.
All tests use the same constants and no trajectory space occurs in
the hypotheses. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree

open MeasureTheory NonGaussian Stress.Fixed
open UniqueCFT.Report (Law)
open Letter (Word)
open Gap.Report (Test)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem prediction (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
      ∀ {A H : Type} [Fintype A] [Fintype H] [MeasurableSpace A] [MeasurableSpace H]
        [StandardBorelSpace A] [StandardBorelSpace H] [Nonempty A] [Nonempty H]
        {q : Measure (Site → H)} {p : Measure (Site → A)}
        [IsProbabilityMeasure q] [IsProbabilityMeasure p] {r k m n : ℕ}
        {K : Site → Word H r → Law A} {B : ℝ} {f : Word H k → ℝ} {G : (Site → A) → ℝ},
        k ≤ combine m r → m ≤ n → Output K q p → Predicts K q p f G →
        Test f B → Integrable G p → Measurable G →
        (m+16 ≤ n → Visits ν q id K n δ) →
          (∫ z, |G z - (p[G | MeasurableSpace.comap (window (box n)) inferInstance]) z|^2 ∂p) ≤
            (C * (1+(n:ℝ)) * Real.exp (-(c*((n:ℝ)-m))) * B)^2 := by
  obtain ⟨δ,C,c,hδ,hC,hc,h⟩ := tail hν ht
  refine ⟨δ,C,c,hδ,hC,hc,?_⟩
  intro A H _ _ _ _ _ _ _ _ q p _ _ r k m n K B f G hk hm ho hp hf hg hg' hv
  rw [hp.transfer ho hf hg hg' n]
  exact h hk hm measurable_fst measurable_snd (linked_pair K q)
    (fun hmn => pair_visits K q (hv hmn)) hf

theorem localization (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
        {q : Measure (Site → A)} [IsProbabilityMeasure q] {r k t n : ℕ}
        {K : Site → Word A r → Law A} {B : ℝ} {f : Word A k → ℝ}
        {G : ℕ → (Site → A) → ℝ},
        Output K q q → (∀ i, Adjoint K q q (G i) (G (i+1))) →
        G 0 =ᵐ[q] f ∘ window (box k) → Test f B → Integrable (G (t+1)) q → Measurable (G (t+1)) →
        radius k (extent r t) ≤ n →
        (radius k (extent r t)+16 ≤ n → Visits ν q id (power K t) n δ) →
          (∫ z, |G (t+1) z -
            (q[G (t+1) | MeasurableSpace.comap (window (box n)) inferInstance]) z|^2 ∂q) ≤
            (C * (1+(n:ℝ)) * Real.exp (-(c*((n:ℝ)-radius k (extent r t)))) * B)^2 := by
  obtain ⟨δ,C,c,hδ,hC,hc,h⟩ := prediction hν ht
  refine ⟨δ,C,c,hδ,hC,hc,?_⟩
  intro A _ _ _ _ q _ r k t n K B f G ho ha he hf hg hg' hn hv
  exact h (radius_cover k (extent r t)) hn (ho.iterate t) (stationary ha he t) hf hg hg' hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree
end
