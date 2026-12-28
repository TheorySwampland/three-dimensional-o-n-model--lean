module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Projection

/-!
# Readings odd in one coordinate mirror and even under the common sign

The class contains the readings which are odd under each of the two color
reflections, and also the neutral ones. It is closed under wall
predictions and under the sixth-moment induction.

-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd
open Shell (mirror mirror_nonneg)
open StatisticalMechanics.PhaseDiagram (rotateConfig)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s n : ℕ}

/-- Odd in the mirror orthogonal to axis i, unchanged when all spins change sign. -/
def single (i : Fin 3) : Parity where
  flip j := decide (j = i)
  internal := {LinearIsometryEquiv.neg ℝ}

theorem single_point (i : Fin 3) : (single i).point = (Parity.axial i).point := rfl

theorem neg_sign : LinearIsometryEquiv.neg ℝ ∈ Parity.signs :=
  ⟨fun _ => true, fun _ _ => rfl⟩

theorem Test.single {i : Fin 3} (h : Test r X (.axial i)) : Test r X (single i) := by
  refine ⟨h.bounded, h.support, ?_, h.odd⟩
  rintro O rfl σ τ hs
  exact h.invariant _ neg_sign σ τ hs

/-- The common change of sign as two color reflections. -/
def negate (σ : SpinConfiguration 2) : SpinConfiguration 2 :=
  Report.Projection.turn 1 (Report.Projection.turn 0 σ)

theorem negate_apply (σ : SpinConfiguration 2) (x : Site) :
    (negate σ x).val = -(σ x).val := by
  have he (i : Fin 2) : (negate σ x).val i = -(σ x).val i := by
    simp only [negate, Report.Projection.turn_apply]
    fin_cases i <;> simp
  ext i
  exact he i

theorem negate_unique {σ τ : SpinConfiguration 2} (h : ∀ x, (τ x).val = -(σ x).val) :
    τ = negate σ :=
  funext fun x => Subtype.ext ((h x).trans (negate_apply σ x).symm)

theorem negate_twice (σ : SpinConfiguration 2) : negate (negate σ) = σ :=
  (negate_unique fun x => by rw [negate_apply, neg_neg]).symm

theorem negate_comp (σ : SpinConfiguration 2) (f : Site → Site) :
    negate σ ∘ f = negate (σ ∘ f) :=
  negate_unique fun x => negate_apply σ (f x)

/-- Two conditions characterize the class. -/
theorem test_single {i : Fin 3} (hb : IsBoundedObservable X)
    (hs : DependsOn X (box r : Set Site)) (hn : ∀ σ, X (negate σ) = X σ)
    (ho : ∀ σ, X (σ ∘ (Parity.axial i).point) = -X σ) : Test r X (single i) := by
  refine ⟨hb, hs, ?_, ho⟩
  rintro O rfl σ τ h
  rw [negate_unique h, hn]

theorem Test.negate {i : Fin 3} (h : Test r X (Sector.single i)) (σ : SpinConfiguration 2) :
    X (negate σ) = X σ :=
  h.invariant _ rfl σ _ (negate_apply σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
