module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Basic

/-! Two strictly positive conditional reset kernels. Each microscopic
rank-one vector r is first multiplied by 1 / (1 + r) on both sides
of the operator, so the new vector takes values in (0,1]. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

variable {C A B : Type*} [MeasurableSpace C] [MeasurableSpace A] [MeasurableSpace B]

structure Table (C A B : Type*) [MeasurableSpace C] [MeasurableSpace A] [MeasurableSpace B] where
  ρ : Measure C
  μ : Kernel C A
  ν : Kernel C B
  prob : IsProbabilityMeasure ρ
  markov_left : IsMarkovKernel μ
  markov_right : IsMarkovKernel ν
  r : C → A → ℝ
  s : C → B → ℝ
  measurable_r : Measurable (fun z : C × A => r z.1 z.2)
  measurable_s : Measurable (fun z : C × B => s z.1 z.2)
  r_pos : ∀ c a, 0 < r c a
  s_pos : ∀ c b, 0 < s c b
  r_le : ∀ c a, r c a ≤ 1
  s_le : ∀ c b, s c b ≤ 1

attribute [instance] Table.prob Table.markov_left Table.markov_right

abbrev Pair (C A B : Type*) := C × (A × B) × (A × B)

def ends (z : Pair C A B) : (C × A × B) × (C × A × B) :=
  ((z.1, z.2.1), (z.1, z.2.2))

def rect (u v : Set (C × A × B)) : Set (Pair C A B) := ends ⁻¹' (u ×ˢ v)

namespace Table

variable (D : Table C A B)

def law := D.ρ.compProd (D.μ ×ₖ D.ν)

def pairs := D.ρ.compProd ((D.μ ×ₖ D.ν) ×ₖ (D.μ ×ₖ D.ν))

instance : IsProbabilityMeasure D.law := by unfold law; infer_instance
instance : IsProbabilityMeasure D.pairs := by unfold pairs; infer_instance

def left (f : C × A × B → ℂ) (z : C × A × B) : ℂ :=
  (D.r z.1 z.2.1 : ℂ) * ∫ a, (D.r z.1 a : ℂ) * f (z.1, a, z.2.2) ∂D.μ z.1

def right (f : C × A × B → ℂ) (z : C × A × B) : ℂ :=
  (D.s z.1 z.2.2 : ℂ) * ∫ b, (D.s z.1 b : ℂ) * f (z.1, z.2.1, b) ∂D.ν z.1

def weight (z : Pair C A B) : ℂ :=
  (D.r z.1 z.2.1.1 : ℂ) * D.r z.1 z.2.2.1 * D.s z.1 z.2.1.2 * D.s z.1 z.2.2.2

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset
end
