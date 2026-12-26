module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.History.Weight
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Change

/-! Linear operations on bounded readings in the initial law and along a screened segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset MeasureTheory Report Table.Moment Table.Partition

variable {V Ω I : Type} [MeasurableSpace Ω] {E : (Ω → ℝ) → ℝ}
    {K l : ℕ} {P : Protocol V K} {q : V → Ω → ℝ} {μ : Measure Ω}
    {ζ : Record K → Ω → ℝ} {ξ : Record K}

/-- All expectations used to change coordinates commute with finite linear
combinations of bounded measurable readings. -/
structure Expectation (E : (Ω → ℝ) → ℝ) : Prop where
  sum : ∀ {I : Type} (s : Finset I) (f : I → Ω → ℝ), (∀ i ∈ s, Bounded (f i)) →
    E (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, E (f i)
  smul : ∀ c : ℝ, ∀ f : Ω → ℝ, E (fun σ => c * f σ) = c * E f

theorem expectation_state [IsFiniteMeasure μ] : Expectation (state μ) where
  sum s _ h := integral_finsetSum s fun i hi => (h i hi).integrable μ
  smul c f := integral_const_mul c f

theorem expectation_cond [IsFiniteMeasure μ] (hq : Regular q μ) :
    Expectation (fun H => P.cond q μ l (fun _ => H) ξ) := by
  refine ⟨fun s f h => ?_, fun c _ => P.cond_smul c⟩
  exact P.cond_sum hq s (Φ := fun i _ => f i) fun i hi _ => (h i hi).integrable μ

theorem expectation_screened [IsFiniteMeasure μ] (hq : Regular q μ) (hζ : Weight ζ) :
    Expectation (fun H => P.cond q μ l (fun η σ => ζ η σ * H σ) ξ) := by
  refine ⟨fun s f h => ?_, fun c f => ?_⟩
  · simp only [mul_sum]
    exact P.cond_sum hq s (Φ := fun i η σ => ζ η σ * f i σ)
      fun i hi η => ((bounded (hζ.tame_test η)).mul (h i hi)).integrable μ
  · simp only [mul_left_comm (ζ _ _) c]
    exact P.cond_smul _

namespace Expectation

theorem zero (h : Expectation E) : E 0 = 0 := by
  simpa only [Pi.zero_def, zero_mul] using h.smul 0 0

theorem sum_smul (h : Expectation E) (s : Finset I) (v : I → ℝ)
    (f : I → Ω → ℝ) (hf : ∀ i ∈ s, Bounded (f i)) :
    E (fun σ => ∑ i ∈ s, v i * f i σ) = ∑ i ∈ s, v i * E (f i) := by
  rw [h.sum s (fun i σ => v i * f i σ) fun i hi => (hf i hi).const_mul _]
  exact sum_congr rfl fun _ _ => h.smul _ _

theorem linearOn (h : Expectation E) {Q : I → Ω → ℝ} (hQ : ∀ i, Bounded (Q i)) :
    LinearOn E Q := by
  intro J y s c
  have h' := h.sum_smul s c (fun S σ => ∏ j ∈ S, Q (y j) σ)
    (fun S _ => Bounded.prod _ fun j => hQ (y j))
  simpa only [mul_comm (c _)] using h'

end Expectation

variable {J : Type} [DecidableEq J] [Fintype J]

theorem corrected_bounded (κ : Finset J → ℝ) {H : J → Ω → ℝ}
    (hH : ∀ j, Bounded (H j)) : Bounded (Tensor.corrected κ H) :=
  Bounded.sum _ fun S => (Bounded.prod S fun j => hH j).mul_const _

theorem appell_bounded (E : (Ω → ℝ) → ℝ) {Q : I → Ω → ℝ} (hQ : ∀ i, Bounded (Q i))
    (x : J → I) : Bounded (Tensor.appell E Q x) :=
  corrected_bounded _ fun j => hQ (x j)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
