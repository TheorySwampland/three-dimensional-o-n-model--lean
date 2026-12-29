module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.ByRectangles
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.OuterTail

/-! Limit positions, and therefore the exterior probability bound,
may be chosen separately along each finer ultrafilter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory Critical Uniqueness QFTInfra.Foundation
open NonGaussian (betaChi)
open scoped Topology BoundedContinuousFunction
open QFTInfra.LatticeMaximalCorrelation (shift translate)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type} {l : Filter ι} {j : ι → ℕ}
  {h : Realizes ν S p u Q} {t : ℝ} {I : Type*} {g : Sheet h l j t I}
  {v : ι → Site} {x : Point 2} {W : ι → Reading}

open Stress.Fixed (IsBoundedObservable)
open NonGaussian.Threshold (reflected free_at_chi)
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open Recovery.Block.Unit (Moving)
open Stress.Fixed.Shell.Slide (raw upper lower ratioCost)

variable {A : ℕ → Set Site} {K : ℕ → Finset Site} {P : ι → Pair} {D L : ι → Set Site}
    {i k : Fin 3} {n r b : ι → ℕ} {q : ℕ} {s z : ι → ℕ}

variable {x₀ y₀ : ι → Site} {a₀ a₁ a₂ a₃ : ι → ℤ} {B : ℝ}

theorem tails_of_tables (h : Realizes ν S p u Q)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (he : ∀ s z : ι → ℕ, (∀ᶠ w in l, |(s w:ℤ)-z w| ≤ b w) →
      ∀ U : Ultrafilter ι, (U : Filter ι) ≤ l →
        let Z := fun w => cluster k (P w) (s w) (z w)
        ∃ (O : Set (Point 2)) (C : ℝ), 0 < C ∧ FiniteSquare h U j O Z C ∧
          ByRectangles h U j O Z (fun w => (rim (K (j w)) : Set Site))) :
    Tails l j K k P b := by
  apply tails_of_dominates
  intro s z hs
  apply Dominates.of_limits hj
  intro U hU X hx hd ht
  obtain ⟨O,C,hc,hf,ha⟩ := he s z hs U hU
  exact (ha.dominates hQ hν hS (hj.mono_left hU) hc hf).transfer hx hd ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
