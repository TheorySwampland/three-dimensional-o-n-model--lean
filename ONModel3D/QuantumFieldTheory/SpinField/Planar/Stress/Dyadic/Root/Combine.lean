module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Compare

/-! Two Palm comparisons at the common cutoff give the full increment
and the initial data for the even and odd mirror estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory


open Displacement

variable {ν : Grid.Law} {r : ℕ} {H H' B J : ℝ} {Z E A A' T : Observable}

/-- The common table cancels exactly. The error contains only the two
changes in cutoff, while the two zeroth moments stay unexpanded. -/
theorem combine {Ξ Ξ' : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ξ']
    {π : Measure Ξ} {π' : Measure Ξ'} [IsProbabilityMeasure π] [IsProbabilityMeasure π']
    {ρ ρ' : ℝ} {X : Ξ → Site → Observable} {X' : Ξ' → Site → Observable}
    (hr : 0 < r) (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ')
    (h : PlanBound π ν r X H) (h' : PlanBound π' ν r X' H')
    (hi : PlanBound.Invariant π r X) (hi' : PlanBound.Invariant π' r X')
    (hu : T - A = shiftSum r (restore π ρ X))
    (hv : T - A' = shiftSum r (restore π' ρ' X'))
    (hz : Z = E + (A' - A)) (he : InBox ν r E)
    (hp : prediction E r +
      prediction (ρ • mean π (fun ξ => total r (X ξ)) -
        ρ' • mean π' (fun ξ => total r (X' ξ))) r ≤ B)
    (hb : 3 * (ρ * H + ρ' * H') ≤ J) :
    let W := restore π ρ X - restore π' ρ' X'
    Rerooted ν r Z E W B ∧ RootMoments ν r W J := by
  have hw := (h.restore_bound hρ hi).sub (h'.restore_bound hρ' hi')
  refine ⟨⟨?_, he, hw.localize, ?_⟩, hw.moments hr hb⟩
  · rw [hz, shiftSum_sub, ← hu, ← hv]
    abel
  · rw [total_sub,total_restore ρ h.finite,total_restore ρ' h'.finite]
    exact hp

/-- Apply the preceding comparison to the two physical probes while
leaving the two cutoff changes as explicitly named observables. -/
theorem probe_change (U : Network) (h : ℕ → ℝ) (a : ℝ) (p : Part) (m n : ℕ) (A A' : Observable) :
    probe U h a p m - probe U h a p n =
      ((probe U h a p m - A') - (probe U h a p n - A)) + (A' - A) := by
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
