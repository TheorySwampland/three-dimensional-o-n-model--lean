module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Bottom
public import Mathlib.Data.Finset.Lattice.Lemmas

/-! Replacement inside a disjoint list. Outside factors
remain present when testing the current raw hit. The mean of the
second report is charged to individual child lists. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

variable {T Ω : Type} [MeasurableSpace Ω] {L : Layout T}
    {I O S : Finset T} {e : T} {b : ℕ} {μ ν : Measure Ω}
    {J g : T → Ω → ℝ} {f : Ω → ℝ} {q C ε B : ℝ}
    {X : Survey T Ω} {V : ℕ}

def total (P : Finset (Finset T)) (q : ℝ) : ℝ := ∑ S ∈ P, q^S.card

structure Budget (P : Finset (Finset T)) (ε q B : ℝ) : Prop where
  gain : 0 < q
  unit : q ≤ 1
  nonneg : 0 ≤ B
  small : total P q ≤ ε
  pay : B * (q^2 + q^2 + total P q) ≤ q

def Covered (X : Survey T Ω) (L : Layout T) (μ ν : Measure Ω) (ε q : ℝ)
    (I : Finset T) : Prop :=
  ∀ {b O}, Batch L b (I ∪ O) → Disjoint I O →
    ∀ g : T → Ω → ℝ, (∀ i ∈ O, Good X L μ ν ε i (g i)) →
      mixed μ X.hit g I O ≤ q^(I.card + 2*O.card)

theorem Covered.raw (h : Covered X L μ ν ε q I) (hb : Batch L b I) :
    moment μ X.hit I ≤ q^I.card := by
  have h' := h (O := ∅) (b := b) (by simpa using hb) (by simp) X.hit (by simp)
  simpa [mixed_fresh] using h'

def Replacement (X : Survey T Ω) (L : Layout T) (μ ν : Measure Ω) (ε B : ℝ)
    (e : T) : Prop :=
  ∀ {I O : Finset T}, e ∉ I ∪ O → Disjoint I O → (∀ i ∈ I ∪ O, L.apart e i) →
    ∀ g : T → Ω → ℝ, (∀ i ∈ O, Good X L μ ν ε i (g i)) →
      mixed μ X.hit g (insert e I) O ≤
        B * (mixed μ X.hit (Function.update g e (X.first e)) I (insert e O) +
          mixed μ X.hit (Function.update g e (X.second e)) I (insert e O) +
          ∑ S ∈ X.choices e, mixed μ X.hit g (S ∪ I) O)

structure Step (X : Survey T Ω) (L : Layout T) (μ ν : Measure Ω) (ε q B : ℝ)
    (e : T) : Prop where
  budget : Budget (X.choices e) ε q B
  children : ∀ S ∈ X.choices e, Children L e S
  first : Good X L μ ν ε e (X.first e)
  record : X.report e (X.second e)
  bounded : Bounded (X.second e)
  mean : (∫ x, X.second e x ∂reference L μ ν e) ≤
    ∑ S ∈ X.choices e, moment (reference L μ ν e) X.hit S
  renew : Replacement X L μ ν ε B e

theorem Step.second (h : Step X L μ ν ε q B e) (hd : Deep X L μ ν ε q)
    (ih : ∀ S ∈ X.choices e, Covered X L μ ν ε q S) :
    Good X L μ ν ε e (X.second e) := by
  refine ⟨h.first.upper,h.record,h.bounded,h.mean.trans ((sum_le_sum ?_).trans h.budget.small)⟩
  intro S hs
  have hc := h.children S hs
  unfold reference
  by_cases he : L.level e < L.pivot
  · rw [ite_eq_left he]
    exact Covered.raw (ih S hs) (hc.first he.le)
  · rw [ite_eq_right he]
    refine (hd S hc.split ?_ X.hit (fun _ _ => Or.inl rfl)).trans ?_
    · exact fun i hi => (not_lt.mp he).trans (hc.later i hi).le
    exact pow_le_pow_of_le_one h.budget.gain.le h.budget.unit (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
