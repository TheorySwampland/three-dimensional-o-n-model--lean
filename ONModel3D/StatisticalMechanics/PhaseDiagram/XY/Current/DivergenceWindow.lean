module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.DivergenceLaw
public import Mathlib.Probability.ProductMeasure

/-! The numbering law on a fixed set of bonds depends only on the counts
on these bonds. The finite and infinite product descriptions therefore use
the same numbering kernel on the observation window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open MeasureTheory

variable {E B : Type}

theorem measurable_sampleTape (j : B ↪ E) :
    Measurable (fun u : E → BondTape => u ∘ j) :=
  Measurable.of_eval fun i => measurable_pi_apply (j i)

theorem measurable_joint_window (j : B ↪ E) :
    Measurable fun p : (Arrow E → ℕ) × (Arrow E → ℕ) => joint p.1 p.2 ∘ j := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  rintro ⟨c,a⟩
  cases c
  · exact (measurable_pi_apply (j i,a)).comp measurable_fst
  · exact (measurable_pi_apply (j i,a)).comp measurable_snd

variable [Fintype B]

theorem measurable_drawBox_joint (j : B ↪ E) :
    Measurable fun p : (Arrow E → ℕ) × (Arrow E → ℕ) =>
      (drawBox (joint p.1 p.2 ∘ j)).toMeasure :=
  (measurable_of_countable (fun k : B → Kind → ℕ => (drawBox k).toMeasure)).comp
    (measurable_joint_window j)

theorem infinitePi_drawBox (k : E → Kind → ℕ) (j : B ↪ E) :
    (Measure.infinitePi (fun e => (draw (k e)).toMeasure)).map (fun u => u ∘ j) =
      (drawBox (k ∘ j)).toMeasure := by
  rw [drawBox,ProbabilityMeasure.toMeasure_pi]
  symm
  apply Measure.pi_eq
  intro s hs
  let t := Function.extend j s (fun _ => Set.univ)
  have ht (i : B) : t (j i) = s i := j.injective.extend_apply s (fun _ => Set.univ) i
  have hp : (fun u : E → BondTape => u ∘ j) ⁻¹' Set.pi Set.univ s =
      Set.pi (↑(Finset.univ.map j) : Set E) t := by
    ext u
    constructor
    · intro hu e he
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
      rw [ht]
      exact hu i (Set.mem_univ i)
    · intro hu i _
      have h := hu (j i) (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      rw [ht] at h
      exact h
  have hm : ∀ e ∈ Finset.univ.map j, MeasurableSet (t e) := by
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
    rw [ht]
    exact hs i
  rw [Measure.map_apply (measurable_sampleTape j) (.univ_pi hs),hp,
    Measure.infinitePi_pi _ hm,Finset.prod_map]
  exact Finset.prod_congr rfl fun i _ => by rw [ht]; rfl

theorem drawBox_marginal [Fintype E] (k : E → Kind → ℕ) (j : B ↪ E) :
    (drawBox k).toMeasure.map (fun u => u ∘ j) = (drawBox (k ∘ j)).toMeasure := by
  have ht := infinitePi_drawBox k j
  rw [Measure.infinitePi_eq_pi] at ht
  exact ht

variable {Λ : Finset Site} {β : ℝ}

def liftBond (j : B ↪ LatticeBond) (h : ∀ i, j i ∈ incidentBonds Λ) :
    B ↪ ↥(incidentBonds Λ) where
  toFun i := ⟨j i,h i⟩
  inj' := fun _ _ he => j.injective (congrArg Subtype.val he)

omit [Fintype B] in
theorem joint_extendCounts (j : B ↪ LatticeBond) (h : ∀ i, j i ∈ incidentBonds Λ)
    (r b : Multiplicity Λ) :
    joint (extendCounts Λ r) (extendCounts Λ b) ∘ j = joint r b ∘ liftBond j h := by
  funext i a
  rcases a with ⟨c,z⟩
  cases c <;> simp only [Function.comp_apply,joint,extendCounts,dite_eq_left (h i)] <;> rfl

theorem numberedLaw_marginal (hβ : 0 ≤ β) (j : B ↪ LatticeBond)
    (h : ∀ i, j i ∈ incidentBonds Λ) :
    (numberedLaw hβ Λ).toMeasure.map (fun u => u ∘ liftBond j h) =
      ((volume .red hβ Λ).toMeasure.prod (volume .blue hβ Λ).toMeasure).bind
        (fun p => (drawBox (joint p.1 p.2 ∘ j)).toMeasure) := by
  rw [numberedLaw_bind,Measure.map_bind (measurable_of_countable _).aemeasurable
    (measurable_sampleTape (liftBond j h)).aemeasurable,
    volume,volume,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_prod_map _ _ (measurable_of_countable _) (measurable_of_countable _),
    Measure.bind_map (measurable_of_countable _).aemeasurable (measurable_drawBox_joint j).aemeasurable]
  apply Measure.bind_congr_right
  filter_upwards with p
  rw [drawBox_marginal]
  change _ = (drawBox (joint (extendCounts Λ p.1) (extendCounts Λ p.2) ∘ j)).toMeasure
  rw [joint_extendCounts j h]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
