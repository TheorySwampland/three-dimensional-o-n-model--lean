module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Limit.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Limit.Window

/-! Terminal separation in a limiting letter chain. For each
fixed finite window the realizing visits may be chosen separately.
No lower bound on the probabilities of the limiting cells is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band

open MeasureTheory ProbabilityTheory Filter
open Stress.Fixed.Gap.Report (error)
open Stress.Fixed.Construction.Mesh.Root
open scoped ProbabilityTheory Topology

variable {Ω U V Y A : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace Y] [MeasurableSpace A] [StandardBorelSpace U] [Nonempty U]
    [StandardBorelSpace A] [Nonempty A] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x : Ω → U} {z : Ω → Site → A} {R : Ω → Y} {m n : ℕ} {ε C : ℝ}

/-- Each finite terminal window is approximated in the joint law,
in the order (reported table, initial record, terminal window). -/
def Approximated (μ : Measure Ω) (x : Ω → U)
    (z : Ω → Site → A) (R : Ω → Y) (m n : ℕ) (ε : ℝ) : Prop :=
  ∀ S : Finset Site,
    ∃ (Ω' : ℕ → Type) (_ : ∀ i, MeasurableSpace (Ω' i))
      (μ' : ∀ i, Measure (Ω' i)) (_ : ∀ i, IsProbabilityMeasure (μ' i))
      (x' : ∀ i, Ω' i → U) (z' : ∀ i, Ω' i → ↥S → A) (R' : ∀ i, Ω' i → Y),
      (∀ i, Measurable (x' i) ∧ Measurable (z' i) ∧ Measurable (R' i)) ∧
      (∀ p : Y × U × (↥S → A),
        Tendsto (fun i => (observed (μ' i) (x' i) (z' i) (R' i)).real {p}) atTop
          (𝓝 ((observed μ x (window S ∘ z) R).real {p}))) ∧
      ∀ᶠ i in atTop, Data (μ' i) (x' i) (z' i) (R' i) m n ε

theorem Approximated.bound [Finite U] [Finite Y] [MeasurableSingletonClass Y] [Finite A]
    (h : Approximated μ x z R m n ε)
    (hε : 0 < ε) (hC : 0 < C) (hc : Probe.Uniform ε C)
    (hx : Measurable x) (hz : Measurable z) (hR : Measurable R) :
    error μ x z R ≤ prefactor C * (1+(n:ℝ))^2 * Real.exp (-(rate*((n:ℝ)-m))) := by
  apply of_windows hx hz hR
  intro S
  obtain ⟨Ω',inst,μ',prob,x',z',R',hf,ht,hd⟩ := h S
  apply finite_limit hx ((measurable_window S).comp hz) hR hf ht
  exact hd.mono fun i hi => estimate hε hC hc (hf i).1 (hf i).2.1 (hf i).2.2 hi

theorem separation_of_approximation :
    ∃ ε C c : ℝ, 0 < ε ∧ 0 < C ∧ 0 < c ∧
    ∀ {Ω U A Y : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace A]
      [MeasurableSpace Y] [StandardBorelSpace U] [StandardBorelSpace A]
      [Nonempty U] [Nonempty A] [Finite U] [Finite Y] [MeasurableSingletonClass Y] [Finite A]
      {μ : Measure Ω} [IsProbabilityMeasure μ] {x : Ω → U} {z : Ω → Site → A} {R : Ω → Y}
      {m n : ℕ}, m ≤ n → Measurable x → Measurable z → Measurable R →
      Approximated μ x z R m n ε →
      error μ x z R ≤ C * (1+(n:ℝ))^2 * Real.exp (-(c*((n:ℝ)-m))) := by
  obtain ⟨ε,C,hε,hC,hc⟩ := Probe.uniform
  refine ⟨ε,prefactor C,rate,hε,prefactor_pos hC,rate_pos,?_⟩
  intro Ω U A Y _ _ _ _ _ _ _ _ _ _ _ _ μ _ x z R m n _ hx hz hR h
  exact h.bound hε hC hc hx hz hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band
end
