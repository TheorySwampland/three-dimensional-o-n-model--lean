module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Price

/-! Select the majority by the last generation used by a report.
Each group can have a different representation on the untilted tree.
The ancestor budget is counted on the whole batch before selection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open Real (exp)

variable {T Ω : Type} [MeasurableSpace Ω] {μ ν : Measure Ω}
    {L : Layout T} {Z : Survey T Ω} {ε a D χ H z : ℝ} {d b : ℕ}
    {I J : Finset T} {g : T → Ω → ℝ}
    {σ : ProbabilityMeasure (SpinConfiguration 2)} {r₀ : ℕ}

/-- One response to a mixed product. The private observations used
for the single-box estimates are the very ones used in the comparison. -/
def Compared (σ : ProbabilityMeasure (SpinConfiguration 2)) (r₀ : ℕ)
    (μ ν : Measure Ω) (L : Layout T) (D χ ε : ℝ)
    (k : ℕ) (J : Finset T) (g : T → Ω → ℝ) : Prop :=
  ∃ (X : Type) (_ : MeasurableSpace X) (ρ : Measure X) (f : T → X → ℝ),
    Nonempty (LocalProduct σ r₀ ρ J f) ∧
    (∀ i ∈ J, Bounded (f i) ∧
      (∫ x, f i x ∂ρ) ≤ (∫ x, g i x ∂reference L μ ν i) + ε) ∧
    moment μ g J ≤ exp (D*k) * (moment ρ f J)^χ

theorem Compared.cost [IsFiniteMeasure μ]
    (hp : Price σ r₀ H z) (he : ε+ε ≤ exp (-H)) (ha : 0 ≤ a) (hD : 0 ≤ D)
    (hχ : 0 ≤ χ) (hz : 2*(D + 2*a) ≤ z*χ)
    (hg : ∀ i ∈ I, Good Z L μ ν ε i (g i)) (hj : J ⊆ I) (hm : I.card ≤ 2*J.card)
    (hc : Compared σ r₀ μ ν L D χ ε I.card J g) :
    moment μ g I ≤ exp (-a)^(2*I.card) := by
  have hb : ∀ i ∈ I, Bounded (g i) := fun i hi => (hg i hi).bounded
  have hb' : ∀ i ∈ J, Bounded (g i) := fun i hi => hb i (hj hi)
  obtain ⟨X,_,ρ,f,hp',hf,hc⟩ := hc
  refine (integral_mono ((bounded_reading hb).integrable μ)
    ((bounded_reading hb').integrable μ) (reading_anti hb hj)).trans ?_
  refine majority_cost ha hD hχ hz hm ?_ hc (hp hp' ?_)
  · exact integral_nonneg (bounded_reading (I := J) (g := f) (fun i hi => (hf i hi).1)).lower
  exact fun i hi => (hf i hi).2.trans ((add_le_add (hg i (hj hi)).small le_rfl).trans he)

/-- Two classes, depending on the position of the last input letter
relative to the tilt. -/
def Grouped (σ : ProbabilityMeasure (SpinConfiguration 2)) (r₀ : ℕ)
    (μ ν : Measure Ω) (L : Layout T) (Z : Survey T Ω) (D χ ε : ℝ)
    (P : T → Prop) : Prop :=
  ∀ {b I}, Batch L b I → ∀ (J : Finset T), J ⊆ I → (∀ i ∈ J, P i) →
    I.card ≤ 2*J.card → I.Nonempty → ∀ g : T → Ω → ℝ,
    (∀ i ∈ J, Bounded (g i) ∧ L.level i ≤ L.last ∧ Z.report i (g i)) →
      Compared σ r₀ μ ν L D χ ε I.card J g

theorem sparse_of_groups [IsProbabilityMeasure μ]
    (hp : Price σ r₀ H z) (he : ε+ε ≤ exp (-H)) (ha : 0 ≤ a) (hD : 0 ≤ D)
    (hχ : 0 ≤ χ) (hz : 2*(D + 2*a) ≤ z*χ)
    (shallow : Grouped σ r₀ μ ν L Z D χ ε (fun i => L.level i + d < L.pivot))
    (deep : Grouped σ r₀ μ ν L Z D χ ε (fun i => L.pivot ≤ L.level i + d)) :
    Sparse Z L μ ν ε (exp (-a)) := by
  intro b I hb g hg
  rcases I.eq_empty_or_nonempty with rfl|hi
  · simp [moment,reading]
  have aux (P : T → Prop) [DecidablePred P] (h : Grouped σ r₀ μ ν L Z D χ ε P)
      (hm : I.card ≤ 2*(I.filter P).card) : moment μ g I ≤ exp (-a)^(2*I.card) := by
    have hj := filter_subset P I
    exact Compared.cost hp he ha hD hχ hz hg hj hm (h hb _ hj
      (fun _ hj => (mem_filter.mp hj).2) hm hi g (fun i h' =>
        ⟨(hg i (hj h')).bounded,(hg i (hj h')).upper,(hg i (hj h')).record⟩))
  have h := I.card_filter_add_card_filter_not (fun i => L.level i + d < L.pivot)
  by_cases hm : I.card ≤ 2*(I.filter fun i => L.level i + d < L.pivot).card
  · exact aux (fun i => L.level i + d < L.pivot) shallow hm
  apply aux (fun i => ¬ L.level i + d < L.pivot)
  · intro b I hb J hj hp
    exact deep hb J hj (fun i hi => not_lt.mp (hp i hi))
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
