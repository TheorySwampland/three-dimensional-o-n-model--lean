module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Kernel

/-! Conditional coordinates for a finite collection of holes.
The common record is the first coordinate. Sections and null sets
are taken under the product of the conditional marginal laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open MeasureTheory ProbabilityTheory
open scoped Classical

abbrev Code := ℕ → Bool

structure Chart (ι C X : Type*) [MeasurableSpace C] [MeasurableSpace X] where
  base : Measure C
  prob : IsProbabilityMeasure base
  slot : ι → Kernel C X
  markov : ∀ i, IsMarkovKernel (slot i)
  event : Set (C × (ι → X))
  measurable : MeasurableSet event

attribute [instance] Chart.prob Chart.markov

variable {ι C X : Type*}

def combine (I : Set ι) (a : I → X) (b : ↥(Iᶜ) → X) : ι → X :=
  (Equiv.piEquivPiSubtypeProd (· ∈ I) (fun _ => X)).symm (a,b)

@[simp] theorem combine_left (I : Set ι) (a : I → X) (b : ↥(Iᶜ) → X) (i : I) :
    combine I a b i.val = a i := by
  simp [combine,Equiv.piEquivPiSubtypeProd]

@[simp] theorem combine_right (I : Set ι) (a : I → X) (z : ↥(Iᶜ) → X) (b : ↥(Iᶜ)) :
    combine I a z b.val = z b := by
  have h : b.val ∉ I := b.property
  simp [combine,Equiv.piEquivPiSubtypeProd,h]

variable [MeasurableSpace C] [MeasurableSpace X]

namespace Chart

variable (q : Chart ι C X) (I : Set ι)

def slice (c : C) (b : ↥(Iᶜ) → X) : Set (I → X) :=
  {a | (c, combine I a b) ∈ q.event}

variable [Fintype ι]

def law : Measure (C × (ι → X)) := Product.law q.base q.slot

instance : IsProbabilityMeasure q.law :=
  inferInstanceAs (IsProbabilityMeasure (Product.law q.base q.slot))

def rows : Kernel C (I → X) := joint (fun i : I => q.slot i.val)

instance : IsMarkovKernel (q.rows I) :=
  inferInstanceAs (IsMarkovKernel (joint (fun i : I => q.slot i.val)))

theorem rows_apply (c : C) :
    q.rows I c = Measure.pi (fun i : I => q.slot i.val c) := rfl

theorem law_ae {p : C × (ι → X) → Prop} (hp : MeasurableSet {z | p z}) :
    (∀ᵐ z ∂q.law, p z) ↔ ∀ᵐ c ∂q.base, ∀ᵐ x ∂Measure.pi (fun i => q.slot i c), p (c,x) :=
  Product.law_ae q.base q.slot hp

theorem split_preserving (c : C) :
    MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∈ I))
      (Measure.pi (fun i => q.slot i c)) ((q.rows I c).prod (q.rows Iᶜ c)) := by
  rw [rows_apply, rows_apply]
  convert measurePreserving_piEquivPiSubtypeProd (fun i => q.slot i c) (· ∈ I) using 4

def Positive : Prop :=
  ∀ᵐ c ∂q.base, ∀ᵐ b ∂q.rows Iᶜ c, 0 < q.rows I c (q.slice I c b)

def Slices : Prop :=
  ∀ᵐ c ∂q.base, ∃ good : Set (↥(Iᶜ) → X),
    (∀ᵐ b ∂q.rows Iᶜ c, b ∈ good) ∧
    ∀ b ∈ good, ∀ b' ∈ good,
      (∀ᵐ a ∂q.rows I c, a ∈ q.slice I c b ↔ a ∈ q.slice I c b') ∨
      ∀ᵐ a ∂q.rows I c, ¬ (a ∈ q.slice I c b ∧ a ∈ q.slice I c b')

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
end
