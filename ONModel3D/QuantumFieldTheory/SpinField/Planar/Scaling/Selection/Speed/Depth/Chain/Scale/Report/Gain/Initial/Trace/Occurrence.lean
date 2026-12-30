module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Wash.Chance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Tail
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Tail

/-! Local events and their separated selections are fixed finite-table events. With strict slack in the local probabilities their bounds persist under entrywise limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Filter Meet MeasureTheory StatisticalMechanics Reference
open Carrier.Tier (Route coarse duo Masks)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open UniqueCFT.Report (Law)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2
open Meet.Reading (project)
open Clump (crowded)

variable {A : Type} [Fintype A] [MeasurableSpace A]
    {z : Letters A} {ν : ProbabilityMeasure Ω} {h s k : ℕ} {b p c : ℝ}

theorem chance_cylinder [MeasurableSingletonClass A] (z : Letters A)
    (S : Finset Site) (E : Set (Pattern A S)) :
    chance z S E = z.toMeasure.real (cylinder S E) := by
  let V := univ.filter (fun x : Pattern A S => x ∈ E)
  have he : (V : Set (Pattern A S)) = E := by ext; simp [V]
  have hm : chance z S E = z.toMeasure.real (cylinder S (V : Set (Pattern A S))) :=
    sum_measureReal_preimage_singleton (μ := z.toMeasure) V
      (f := S.restrict (π := fun _ : Site => A))
      (fun x _ => Meet.Reading.measurable_event S x) (fun _ _ => measure_ne_top _ _)
  rwa [he] at hm

theorem Approaches.probability {ι : Type} {l : Filter ι} {v : ι → Letters A}
    (a : Approaches l v z) (S : Finset Site) (E : Set (Pattern A S)) :
    Tendsto (fun i => chance (v i) S E) l (𝓝 (chance z S E)) :=
  tendsto_finsetSum _ fun x _ => a S x

/-- A bound on the probability of finding k separated sites with rare local events. -/
def SelectionBound (z : Letters A) (h s k : ℕ) (b p c : ℝ) : Prop :=
  ∀ {T S : Finset Site}, Buffered T S h → (S.card:ℝ) ≤ b →
    ∀ E : Site → Set (Pattern A S), (∀ i ∈ T, Local (window h i) fun x => x ∈ E i) →
    (∀ i ∈ T, chance z S (E i) < p) → chance z S (crowded T s k E) ≤ c

variable [MeasurableSingletonClass A]

theorem Physical.selection (a : Physical ν z)
    (ha : ∀ {l} (P : Sensor A 0 l), SelectionBound (signalLaw ν P) h s k b p c) :
    SelectionBound z h s k b p c := by
  obtain ⟨I,f,hf,L,U,hu⟩ := a
  let _ : f.NeBot := hf
  intro T S hg hS E hl he
  refine le_of_tendsto (hu.probability S (crowded T s k E)) ?_
  have hm : ∀ᶠ j in f, ∀ i ∈ T, chance (signalLaw ν (U j)) S (E i) < p :=
    (eventually_all_finset _).mpr fun i hi =>
      (hu.probability S (E i)).eventually (gt_mem_nhds (he i hi))
  exact hm.mono fun j hj => ha (U j) hg hS E hl hj

variable [Nonempty A]

/-- Localize each event to its own window before applying the bound in the spin system. -/
theorem selection_of_windows (z : Letters A)
    (a : ∀ (T : Finset Site), (T.card:ℝ) ≤ b →
      ∀ E : ∀ i, Set (Pattern A (window h i)),
      (∀ i ∈ T, z.toMeasure.real (cylinder (window h i) (E i)) ≤ p) →
      z.toMeasure.real (crowded T s k (fun i => cylinder (window h i) (E i))) ≤ c) :
    SelectionBound z h s k b p c := by
  intro T S hg hS E hl he
  let U (i) : Set (Pattern A (window h i)) := {y | (fun j : ↥S => fill y j.val) ∈ E i}
  have hu (i) (hi : i ∈ T) (x : Pattern A S) : x ∈ E i ↔ project (hg i hi) x ∈ U i := by
    refine Iff.of_eq (hl i hi x _ ?_)
    intro j hj
    exact (fill_apply (project (hg i hi) x) hj).symm
  have hp (i) (hi : i ∈ T) : z.toMeasure.real (cylinder (window h i) (U i)) ≤ p := by
    rw [← chance_cylinder,← chance_pull z (hg i hi)]
    have h₁ : {x | project (hg i hi) x ∈ U i} = E i := Set.ext fun x => (hu i hi x).symm
    rw [h₁]
    exact (he i hi).le
  have hb := a T ((Nat.cast_le.mpr (card_le_card hg.subset)).trans hS) U hp
  rw [chance_cylinder]
  refine (measureReal_mono ?_).trans hb
  intro x hx
  obtain ⟨P,hP,hk,hsep⟩ := hx
  refine ⟨P,fun i hi => ?_,hk,hsep⟩
  obtain ⟨hi,hx⟩ := mem_filter.mp (hP hi)
  exact mem_filter.mpr ⟨hi,(hu i hi (S.restrict x)).mp hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
