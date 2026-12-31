module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Delete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Bias

/-! Replace rows above the observation by arbitrary fixed laws.
The same price factors remain valid because each priced mother is
in the retained range. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset MeasureTheory StatisticalMechanics NonGaussian
open Raw (Evidence Weight Draw pin density)
open Raw.Exchange (Carries)
open Frontier (Bounded Ordered)
open UniqueCFT.Report (Law)
open scoped ENNReal Classical

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    {Λ : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {K J : Ordered I A (Pattern 2 Λ)}
    {w v : Weight Λ (∀ i, A i)} {D : Evidence (∀ i, A i)}
    {x : Draw Λ (∀ i, A i)} {P : Finset I}
    {p f : Draw Λ (∀ i, A i) → ℝ}

namespace Delete

def frozen (K : Ordered I A (Pattern 2 Λ)) (P : Finset I)
    (x : Draw Λ (∀ i, A i)) : Ordered I A (Pattern 2 Λ) where
  level := K.level
  kernel i η u := if i ∈ P then K.kernel i η u else K.kernel i x.1 x.2
  earlier i η u v he := by
    split
    · exact K.earlier i η u v he
    rfl

omit [Fintype I] [∀ i, Nonempty (A i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSingletonClass (A i)] in
theorem change (h : K.Closed P) : Change K (frozen K P x) P where
  level := rfl
  left := h
  right η i hi u v he := by
    simp only [frozen,ite_eq_left hi]
    exact h η i hi u v he
  same _ _ hi := funext fun _ => (ite_eq_left hi).symm

omit [Fintype I] [∀ i, Nonempty (A i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSingletonClass (A i)] in
theorem measurable (h : ∀ i u, Measurable fun η => (K.kernel i η u).mass (u i))
    (i : I) (u : ∀ i, A i) :
    Measurable fun η => ((frozen K P x).kernel i η u).mass (u i) := by
  by_cases hi : i ∈ P
  · simpa only [frozen,ite_eq_left hi] using h i u
  simp only [frozen,ite_eq_right hi]
  exact measurable_const

variable {B : Board Λ A}

def shrink (B : Board Λ A) (P : Finset I) : Board Λ A where
  letter := B.letter
  equiv := B.equiv
  child i j := i ∈ P ∧ B.child i j
  raw i j := i ∈ P ∧ B.raw i j

omit [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSingletonClass (A i)] in
theorem inputs {i : I} {u v : Draw Λ (∀ i, A i)} (hi : i ∈ P)
    (h : (shrink B P).Inputs i u v) : B.Inputs i u v :=
  ⟨fun j hj => h.letters j ⟨hi,hj⟩,fun j hj => h.raw j ⟨hi,hj⟩⟩

omit [Fintype I] [∀ i, Nonempty (A i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSingletonClass (A i)] in
theorem feeds (h : B.Feeds K) : (shrink B P).Feeds (frozen K P x) := by
  intro i u v he
  simp only [frozen]
  split
  · exact h i u v (inputs ‹_› he)
  rfl

def bias (d : Bias B) (h : d.terms ⊆ P) : Bias (shrink B P) where
  terms := d.terms
  external := d.external
  factor := d.factor
  local_eq _ hi _ _ he := d.local_eq _ hi _ _ (inputs (h hi) he)

end Delete

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
