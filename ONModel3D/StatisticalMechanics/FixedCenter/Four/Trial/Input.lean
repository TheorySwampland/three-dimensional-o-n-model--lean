module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial.Model

/-! Causality and the one-dimensional estimate needed when a site is actually read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial

open MeasureTheory Moderate Moderate.Sweep Scan
open scoped Classical

variable {T C : Type} [Fintype T] [DecidableEq T] [DecidableEq C] {R m : ℕ}

variable (V : Test T C R m)

structure Test.Valid : Prop where
  plan : V.plan.Valid
  measurable : ∀ ω i, MeasurableSet (V.stop ω i)
  coefficient : ∀ ω i, Tame (V.center ω i)
  bill : ∀ ω i, Tame (V.charge ω i)
  unique : ∀ ω z i j, V.place i = V.place j → z ∈ V.stop ω i → z ∈ V.stop ω j → i = j
  known : ∀ ω i z z', (∀ v ∈ V.past ω i z, ∀ c, z (v,c) = z' (v,c)) →
    (z ∈ V.stop ω i ↔ z' ∈ V.stop ω i) ∧ V.center ω i z = V.center ω i z'
  causal : ∀ i ω ω', (∀ j < i, V.plan.bit ω j = V.plan.bit ω' j) →
    V.stop ω i = V.stop ω' i ∧ V.center ω i = V.center ω' i ∧ V.charge ω i = V.charge ω' i

variable [Fintype C]

structure Test.Estimate (D : Data (Vertex T) C) (h K : ℝ) : Prop where
  field : ∀ x : T, D.field (.inr x) = h
  pos : 0 < h
  nonneg : 0 ≤ K
  visit : ∀ ω i (w w' w'' : Sample T C → ℝ),
    Smooth (V.coord i) w w' → Smooth (V.coord i) w' w'' →
    (∀ z ∈ V.stop ω i, ∀ z', (∀ v ∈ V.past ω i z, ∀ c, z (v,c) = z' (v,c)) →
      V.Y (V.plan.site i) z = V.Y (V.plan.site i) z' → w z = w z' ∧ w' z = w' z') →
    ∀ η : ℝ, 0 < η →
      |∫ z, (V.stop ω i).indicator (fun z => D.mag (V.place i) z *
          (V.Y (V.plan.site i) z - V.center ω i z) * w z) z ∂D.law| ≤
        ∫ z, (V.stop ω i).indicator (fun z => K / η * V.charge ω i z +
          η * (D.two (V.place i) (V.place i) z * w' z ^ 2)) z ∂D.law

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial
end
