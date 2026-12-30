module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Moment

/-! The two tests of sparsity. A report is allowed
to see the local history and a fixed number of extra levels.
A raw hit may also see the microscopic boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

variable {T Ω : Type} [MeasurableSpace Ω] {L : Layout T}
    {I O S : Finset T} {e : T} {b : ℕ} {μ ν : Measure Ω}
    {J g : T → Ω → ℝ} {f : Ω → ℝ} {q C ε B : ℝ}

/-- Each upper task specifies two report functions and a list
of possible sets of raw hits strictly below it. -/
structure Survey (T Ω : Type) where
  hit : T → Ω → ℝ
  first : T → Ω → ℝ
  second : T → Ω → ℝ
  report : T → (Ω → ℝ) → Prop
  choices : T → Finset (Finset T)

variable {X : Survey T Ω}

def reference (L : Layout T) (μ ν : Measure Ω) (e : T) : Measure Ω :=
  if L.level e < L.pivot then μ else ν

structure Good (X : Survey T Ω) (L : Layout T) (μ ν : Measure Ω) (ε : ℝ)
    (e : T) (f : Ω → ℝ) : Prop where
  upper : L.level e ≤ L.last
  record : X.report e f
  bounded : Bounded f
  small : (∫ x, f x ∂reference L μ ν e) ≤ ε

/-- Only letter reports are used in the tilted estimate. -/
def Sparse (X : Survey T Ω) (L : Layout T) (μ ν : Measure Ω) (ε q : ℝ) : Prop :=
  ∀ {b I}, Batch L b I → ∀ (g : T → Ω → ℝ), (∀ i ∈ I, Good X L μ ν ε i (g i)) →
    moment μ g I ≤ q^(2*I.card)

/-- After deleting the tilt, the reference estimate is available
also for raw hits, with room in the exponent. -/
def Deep (X : Survey T Ω) (L : Layout T) (μ ν : Measure Ω) (ε q : ℝ) : Prop :=
  ∀ I : Finset T, (I : Set T).Pairwise L.apart → (∀ i ∈ I, L.pivot ≤ L.level i) →
    ∀ (g : T → Ω → ℝ), (∀ i ∈ I, g i = X.hit i ∨ Good X L μ ν ε i (g i)) →
      moment ν g I ≤ q^(4*I.card)

theorem good_insert (h : ∀ i ∈ O, Good X L μ ν ε i (g i))
    (hf : Good X L μ ν ε e f) :
    ∀ i ∈ insert e O, Good X L μ ν ε i (Function.update g e f i) := by
  intro i hi
  by_cases h' : i = e
  · subst i
    rw [Function.update_self]
    exact hf
  rw [Function.update_of_ne h']
  exact h i ((mem_insert.mp hi).resolve_left h')

/-- Extra depth is chosen only after the comparison constant and
the number of tasks above the tilt are fixed. -/
structure Reserve (L : Layout T) (μ ν : Measure Ω) (q C : ℝ) (V : ℕ) : Prop where
  gain : 0 < q
  unit : q ≤ 1
  nonneg : 0 ≤ C
  compare : ∀ f : Ω → ℝ, Bounded f → (∫ x, f x ∂μ) ≤ C * ∫ x, f x ∂ν
  few : ∀ I : Finset T, (I.filter fun i => L.level i < L.pivot).card ≤ V
  late : ∀ k : ℕ, L.last < L.pivot + 2*L.width*k → C * q^(4*(k-V)) ≤ q^(2*k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
