module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Tail.Limit

/-! Spatial decay of the reverse prediction for genuine private
letter observations. A local estimate in one free reference box
controls the prediction on the entire limiting letter array. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter

open NonGaussian Filter MeasureTheory Stress.Fixed
open Recovery.Layer.Band (window measurable_window observed)
open Gap.Report (Test)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

/-- For each finite terminal window, the observed joint masses are
limits of actual spin experiments. The successful visits may differ
from window to window. -/
def Visits {E U A : Type} [MeasurableSpace E] [MeasurableSpace U]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (ν : ProbabilityMeasure Ω) (μ : Measure E) (x : E → U) (z : E → Site → A)
    (m n : ℕ) (δ : ℝ) : Prop :=
  ∀ S : Finset Site,
    ∃ (E' : ℕ → Type) (_ : ∀ i, MeasurableSpace (E' i))
      (μ' : ∀ i, Measure (E' i)) (_ : ∀ i, IsProbabilityMeasure (μ' i))
      (x' : ∀ i, E' i → U) (z' : ∀ i, E' i → ↥S → A) (R' : ∀ i, E' i → Word A n),
      (∀ i, Measurable (x' i) ∧ Measurable (z' i) ∧ Measurable (R' i)) ∧
      (∀ p : Word A n × U × (↥S → A),
        Tendsto (fun i => (observed (μ' i) (x' i) (z' i) (R' i)).real {p}) atTop
          (𝓝 ((observed μ x (window S ∘ z) (window (box n) ∘ z)).real {p}))) ∧
      ∀ᶠ i in atTop, m+16 ≤ n → Nonempty (Model ν (μ' i) (x' i) (z' i) (R' i) m δ)

/-- The accuracy and rate are independent of the alphabet, the
number of preceding updates, the terminal radius and the test. -/
theorem tail (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
    ∀ {E U A : Type} [MeasurableSpace E] [MeasurableSpace U] [Fintype A] [MeasurableSpace A]
      [MeasurableSingletonClass A] [StandardBorelSpace U] [StandardBorelSpace A]
      [Nonempty U] [Nonempty A] [Finite U]
      {μ : Measure E} [IsProbabilityMeasure μ] {x : E → U} {z : E → Site → A} {m n : ℕ},
      m ≤ n → Measurable x → Measurable z → Visits ν μ x z m n δ →
      ∀ {B : ℝ} {f : U → ℝ}, Test f B →
        (∫ a, |(μ[f ∘ x | MeasurableSpace.comap z inferInstance]) a -
          (μ[f ∘ x | MeasurableSpace.comap (window (box n) ∘ z) inferInstance]) a|^2 ∂μ) ≤
          (C * (1+(n:ℝ)) * Real.exp (-(c*((n:ℝ)-m))) * B)^2 := by
  obtain ⟨ε,C,c,hε,hC,hc,h⟩ := Tail.limit
  obtain ⟨δ,hδ,hd⟩ := data hν ht hε
  refine ⟨δ,C,c,hδ,hC,hc,?_⟩
  intro E U A _ _ _ _ _ _ _ _ _ _ μ _ x z m n hmn hx hz hv B f hf
  have hw := measurable_window (A := A) (box n)
  refine h (μ := μ) (x := x) (z := z) (R := window (box n) ∘ z) hmn hx hz
    (hw.comp hz) (hw.comp (comap_measurable z)).comap_le ?_ hf
  intro S
  obtain ⟨E',inst,μ',prob,x',z',R',hm,hp,he⟩ := hv S
  exact ⟨E',inst,μ',prob,x',z',R',hm,hp,he.mono fun i hi =>
    hd (hm i).1 (hm i).2.1 (hm i).2.2 hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
end
