module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Law
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Fourth
public import ONModel3D.StatisticalMechanics.PhaseDiagram.BondReading

/-! The two one-colour laws on the original lattice bonds. The red law
retains crossing bonds to the aligned exterior. The blue law gives them
rate zero. Both use the same incidence set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

namespace Current

variable {β : ℝ} {Λ S : Finset Site}

inductive Colour
  | red
  | blue
  deriving DecidableEq, Fintype

def interaction (c : Colour) (β : ℝ) (Λ : Finset Site) : ↥(incidentBonds Λ) → ℝ :=
  match c with
  | .red => fun _ => β
  | .blue => freeCoupling β Λ Λ

def spinLaw (c : Colour) (β : ℝ) (Λ : Finset Site) : ProbabilityMeasure (SpinConfiguration 2) :=
  match c with
  | .red => plusLaw β Λ
  | .blue => freeLaw β Λ

def spinState (c : Colour) (β : ℝ) : ProbabilityMeasure (SpinConfiguration 2) :=
  match c with
  | .red => plusState β
  | .blue => freeState β

theorem state_stationary (c : Colour) (hβ : 0 ≤ β) :
    IsTranslationInvariant (spinState c β) := by
  cases c
  · exact plus_stationary hβ
  · exact freeState_stationary hβ

theorem tendsto_spinLaw (c : Colour) (hβ : 0 ≤ β) {ι : Type*} {l : Filter ι}
    {Ω : ι → Finset Site} (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i) :
    Tendsto (fun i => spinLaw c β (Ω i)) l (𝓝 (spinState c β)) := by
  cases c
  · exact tendsto_plusLaw hβ hΩ
  · exact tendsto_freeLaw hβ hΩ

theorem interaction_nonneg (c : Colour) (hβ : 0 ≤ β) (Λ : Finset Site) :
    ∀ e, 0 ≤ interaction c β Λ e := by
  cases c
  · exact fun _ => hβ
  · exact freeCoupling_nonneg hβ _ _

theorem interaction_le (c : Colour) (hβ : 0 ≤ β) (Λ : Finset Site) (e : ↥(incidentBonds Λ)) :
    interaction c β Λ e ≤ β := by
  cases c
  · exact le_rfl
  · change freeCoupling β Λ Λ e ≤ β
    unfold freeCoupling
    split
    · exact le_rfl
    · exact hβ

theorem interaction_eq (c : Colour) (β : ℝ) (e : ↥(incidentBonds Λ))
    (hx : e.val.1 ∈ Λ) (hy : target e.val ∈ Λ) : interaction c β Λ e = β := by
  cases c
  · rfl
  · exact ite_eq_left (And.intro hx hy)

theorem spinLaw_moment (c : Colour) (β : ℝ) (h : S ⊆ Λ) (p : Charge ↥S) :
    (moment (spinLaw c β Λ) p).re =
      fourier (bondCharge Λ) (interaction c β Λ) (extendCharge h p) := by
  cases c
  · exact plusLaw_moment β h p
  · exact freeLaw_moment β h p

theorem spinLaw_bond (c : Colour) (β : ℝ) (e : ↥(incidentBonds Λ))
    (hx : e.val.1 ∈ Λ) (hy : target e.val ∈ Λ) :
    readings (spinLaw c β Λ) (bondValue 2 e.val) =
      fourier (bondCharge Λ) (interaction c β Λ) (bondCharge Λ e) := by
  have ht : observe (chargeTest (bondCharge Λ e) 1) = bondValue 2 e.val := by
    ext σ
    rw [bondValue_apply,inner_eq]
    change re (bondCharge Λ e (points ↥Λ (fun i => σ i.val)) * 1) = _
    simp only [bondCharge,inside,dite_eq_left hx,dite_eq_left hy,mul_one]
    rfl
  have he : extendCharge (Finset.Subset.refl Λ) (bondCharge Λ e) = bondCharge Λ e := by
    apply DFunLike.ext
    intro x
    rfl
  rw [← ht,readings_charge_one,spinLaw_moment c β (Finset.Subset.refl Λ),he]

abbrev Multiplicity (Λ : Finset Site) := Arrow ↥(incidentBonds Λ) → ℕ

def boxLaw (c : Colour) (hβ : 0 ≤ β) (Λ : Finset Site) : ProbabilityMeasure (Multiplicity Λ) :=
  law (bondCharge Λ) (interaction_nonneg c hβ Λ)

theorem box_count (c : Colour) (hβ : 0 ≤ β) (e : ↥(incidentBonds Λ))
    (hx : e.val.1 ∈ Λ) (hy : target e.val ∈ Λ) :
    Integrable (fun m => (count m e : ℝ)) (boxLaw c hβ Λ).toMeasure ∧
      (∫ m, (count m e : ℝ) ∂(boxLaw c hβ Λ).toMeasure) =
        β * readings (spinLaw c β Λ) (bondValue 2 e.val) := by
  obtain ⟨hi,he⟩ := law_count (bondCharge Λ) (interaction_nonneg c hβ Λ) e
  rw [interaction_eq c β e hx hy,← spinLaw_bond c β e hx hy] at he
  exact ⟨hi,he⟩

end Current

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
