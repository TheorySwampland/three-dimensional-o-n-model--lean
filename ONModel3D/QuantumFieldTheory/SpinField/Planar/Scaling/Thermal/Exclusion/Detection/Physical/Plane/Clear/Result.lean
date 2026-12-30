module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Clear.Layer

/-! A one-sided angular comparison and two offset readings suffice
for the physical test on the finite wall. The rest of the wall is
handled by weak magnetic localization only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory Critical Uniqueness StatisticalMechanics
open Stiffness.Markov (reindex reindex_symm)
open NonGaussian (betaChi)
open Selection.Network.Eliminate.Origin.Outside (turn turn_preserving)
open Wall (vacuum)
open Wall.Separation (Window)
open Wall.Separation.Patch
open QFTInfra.Foundation Recovery
open Recovery.Plane (Realization Transports)
open Recovery.Strong.Mesh (field)
open Collar (Sample Reads Near Forecast score table)
open scoped Topology BoundedContinuousFunction

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {t c : ℝ} {b : ℕ → ℕ}
    {h : Realizes ν S p u Q} {K V : Set (Point 2)}
    {ι Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {U : Ultrafilter ι} {j : ι → ℕ}
    {D : ℕ → Set Site} {R : ι → Set Site} {τ : Field 2 ≃ᵐ Field 2}
    {F : Field 2 →ᵇ ℝ}
open Wall (Pair)
open Wall.Separation (fieldMeasure)

variable {w s : ℝ} {Γ : Type*} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace Γ]
    [MeasurableSingletonClass Γ] {P : ι → Γ → Pair} {χ : Γ}
    {L A : ι → Ω → Γ} {M : ι → Γ → ProbabilityMeasure Ω} {m : ProbabilityMeasure Γ}

/-- The second label may use the entire retained part of the plane.
Each angular offset is correct under its own normalized insertion. -/
structure Labels (h : Realizes ν S p u Q) (U : Ultrafilter ι) (j : ι → ℕ) (t w s : ℝ)
    (M : ι → Γ → ProbabilityMeasure Ω) (L A : ι → Ω → Γ) : Prop where
  measurable : ∀ i, Measurable (L i)
  support : ∀ i, DependsOn (L i) (face h t w s (j i))
  tight : Tight U L
  event : ∀ k, Strong h U j t (localBox h t w s ∘ j) (entry L k)
  observed : ∀ i, Measurable (A i)
  retained : ∀ i, DependsOn (A i) (kept h t w s (j i))
  sector : ∀ k, Sector U (fun i => (M i k).toMeasure) (offset L A) k

theorem Labels.clear (hl : Labels h U j t w s M L A)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2)) (hj : Tendsto j (U : Filter ι) atTop)
    (hw : 0 < w) (ht : 16*w < t) (hs : outsideRadius w s < 3*w)
    (hd : 0 < insideRadius w s) (hr : insideRadius w s < outsideRadius w s)
    (hχ : χ ≠ 0) (hc : Contest U P χ (boxAt t u ∘ j))
    (h₀ : 0 < m.toMeasure.real {0}) (h₁ : 0 < m.toMeasure.real {χ})
    (hm : Mutual U (extended t u ∘ j) (fun i => mix m (M i))
      (fun i => replaced (kept h t w s (j i)) (ring h t w s (j i))))
    (hz : ∀ i, (M i 0).toMeasure = vacuum)
    (ha : ∀ k, Mutual U (wall h t w s ∘ j) (fun i => (fieldMeasure (P i k)).toMeasure)
      (fun i => (M i k).toMeasure))
    (hD : Dominates U (localBox h t w s ∘ j) (fun _ => vacuum)
      (fun i => (fieldMeasure (P i χ)).toMeasure))
    (hR : Dominates U (Turn.retained h t w s ∘ j) (fun _ => vacuum)
      (fun i => (fieldMeasure (P i χ)).toMeasure)) :
    Wall.Separation.Clear h U j (fun i => P i χ) t := by
  let c := cut h U j t w s
  have hb : Dominates U (extended t u ∘ j) (fun i => (M i 0).toMeasure) (fun _ => vacuum) :=
    fun ε hε => ⟨ε,hε,.of_forall fun i X _ _ hi => by simpa only [hz i] using hi⟩
  have hy : c.Measures P χ L :=
    Wall.Separation.Patch.Cut.Measures.of_offset (D := extended t u ∘ j) (G := kept h t w s ∘ j)
      hj (fun _ => wall_subset ..) (fun _ => Set.sdiff_subset) (fun _ => meet ..)
      hl.measurable hl.support hl.observed hl.retained hl.sector hm.1 hm.2 h₀ h₁
      (fun k => (ha k).1) hb (ha χ).2 hD hR
  exact Collar.detect hc hS hχ hl.measurable hl.support hl.tight hl.event
    (weak h hν hS hQ hj hw ht hs hd hr) hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
