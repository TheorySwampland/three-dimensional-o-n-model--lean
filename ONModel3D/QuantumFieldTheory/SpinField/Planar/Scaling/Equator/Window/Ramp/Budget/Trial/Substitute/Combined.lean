module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Exact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Prepared

/-! Combine the wall and mixed-reading errors on the original law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi)
open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {X : ℝ}


open Plan.Scale
open Relay (Wired TrialThreshold)

variable {η μ : Channel.State} {o : Site} {α C K N h x : ℝ} {r : ℕ}
    {T Q : Finset Site} {j : Tag} {E : Set Sample} {g : Channel.Field → Fin 2 → ℝ}

open LayerBridge.Surface (InRegion)
variable {b c v : ℝ}

/-- The exceptional event when old magnetic and Gaussian answers
disturb the two local readings. -/
structure Perturbation (η : Channel.State) (X : ℝ) (U L Z Q : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) (j : Tag) (v c : ℝ) (E : Set Sample) : Prop where
  observable : Exclusion L Z D A E
  rare : (Magnetic.law η X A).real E ≤ c
  outside : ∀ p ∉ E,
    (∫ y, |Magnetic.nextDensity η X U (L ∪ Z) D A p Q y -
      Magnetic.nextDensity η X U (L ∪ Z) ∅ ∅ p Q y| ∂reference 2 Q) ≤ v ∧
    ∀ i, (Magnetic.prediction η X U (L ∪ Z) D A p j i -
      Magnetic.prediction η X U (L ∪ Z) ∅ ∅ p j i) ^ 2 ≤ v

theorem exclusion_union {F : Set Sample} (e : Exclusion L Z D A E)
    (f : Exclusion L Z D A F) : Exclusion L Z D A (E ∪ F) := by
  refine ⟨e.measurable.union f.measurable, ?_⟩
  intro p q hs hn hm
  exact congrArg₂ Or (e.uses p q hs hn hm) (f.uses p q hs hn hm)

def spinEvent (F : Set Channel.Field) : Set Sample :=
  (fun p : Sample => p.1.1) ⁻¹' F

theorem exclusion_spin {F : Set Channel.Field} (hf : MeasurableSet F)
    (ho : ∀ σ τ, (∀ i ∈ L ∪ Z, σ i = τ i) → (σ ∈ F ↔ τ ∈ F)) :
    Exclusion L Z D A (spinEvent F) :=
  ⟨(measurable_fst.comp measurable_fst) hf, fun p q hs _ _ => propext (ho p.1.1 q.1.1 hs)⟩

theorem prob_spin (η : Channel.State) (X : ℝ) (A : Finset Tag)
    {F : Set Channel.Field} (hf : MeasurableSet F) :
    (Magnetic.law η X A).real (spinEvent F) = η.toMeasure.real F := by
  have hp : MeasurePreserving (fun p : Sample => p.1.1) (Magnetic.law η X A) η.toMeasure :=
    (White.spin_law X η).comp (Magnetic.marginal η X A)
  rw [spinEvent,measureReal_def,← Measure.map_apply hp.measurable hf,hp.map_eq]
  rfl

/-- Combine the bare wall test with the perturbation test, both on
the law of the same experiment. This supplies exactly the histories
used in each two-wall substitution. -/
theorem combined (t : Level ν α C N h r x) (hh : h ≤ margin α / 16384)
    (u : TrialThreshold α C (4 * C * K) N h) (hk : 1 ≤ K)
    (a : Relay.Prepared ν μ η o T (L ∪ Z) α K N h x r b)
    (hQ : Q ⊆ move o (box (2 * radius r N x)))
    (hT : move o (box (wallRadius r N α h x)) ⊆ T)
    (hj : j.2 = (Relay.offset o (trialRadius r N α h x), trialWeight ν r N α h x))
    (hη : InRegion betaChi U η) (hL : L ∪ Z ⊆ U)
    (ht : T ⊆ U \ (L ∪ Z)) (hn : neighborhood T \ T ⊆ L ∪ Z)
    (d : Perturbation η X U L Z Q D A j (N ^ (-(margin α / 4096))) c E) :
    ∃ F : Set Sample, Exclusion L Z D A F ∧ (Magnetic.law η X A).real F ≤ b + c ∧
      ∀ᵐ p ∂Magnetic.law η X A, Compares η X U L Z Q D A j F
        (keep α h (Plan.Scale.Q ν r N) (Plan.Scale.D ν r N) N x) p := by
  let B := Relay.rejected ν μ o T r N α h x
  let F := spinEvent B ∪ E
  have ef : Exclusion L Z D A F :=
    exclusion_union (exclusion_spin a.measurable a.on) d.observable
  refine ⟨F,ef,?_,?_⟩
  · apply (measureReal_union_le _ _).trans
    exact add_le_add ((prob_spin η X A a.measurable).trans_le a.rare) d.rare
  have hi : Q ⊆ T := hQ.trans ((Relay.cube_inside o
    ((Relay.room_twice t).trans t.radii.2.1.le)).trans hT)
  have hs : j.2.1 ⊆ T := by
    rw [hj]
    exact (Relay.offset_subset ..).trans ((Relay.cube_inside o t.radii.2.1.le).trans hT)
  apply ae_of_all
  apply wide t hh u hk a.reference hQ hT a.trial a.inner a.continuous a.bound hj ef
  · intro p hp
    exact le_of_not_gt (fun h' => hp (Or.inl h'))
  · intro p hp
    rw [angular, ← plain_density hη hL ht hn X p hi]
    exact (d.outside p (fun h' => hp (Or.inr h'))).1
  intro p hp i
  rw [trialError, ← plain_prediction hη hL ht hn X p hs]
  exact (d.outside p (fun h' => hp (Or.inr h'))).2 i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
