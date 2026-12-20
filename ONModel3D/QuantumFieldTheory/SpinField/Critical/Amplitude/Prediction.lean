module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Magnetic

/-! The aligned expectation of a function of the actual squared
coordinates is a continuous function of the projected environment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open AxialComparison
open scoped unitInterval

open Charge (Disc discRadius discRadius_nonneg continuous_discRadius spinProj joinSpin)
open Activation (Record pr continuous_pr)
open Sign (Assignment height)
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {D Λ : Finset Site} {β : ℝ}

variable {F : (↥D → I) → ℝ}

def window (D : Finset Site) (i : Fin N) (τ : SpinConfiguration N) (x : ↥D) : I :=
  square i τ x.val

theorem continuous_window (D : Finset Site) (i : Fin N) : Continuous (window D i) :=
  continuous_pi fun x => (continuous_apply x.val).comp (continuous_square i)

theorem window_sample (h : i ≠ j) (hs : D ⊆ Λ) (τ : SpinConfiguration N)
    (U : ↥Λ → Disc i j) (t : ↥Λ → I) (b c : Assignment Λ) :
    window D i (sample h τ U t b c) = scaled (extend τ U) (read hs t) :=
  funext fun x => square_sample h τ U t b c ⟨x.val,hs x.property⟩

def prediction (β : ℝ) (D : Finset Site) (F : (↥D → I) → ℝ) (U : Record i j) : ℝ :=
  mean D (aligned β D (length U)) (F ∘ scaled U)

theorem continuous_profile_param {X : Type} [TopologicalSpace X]
    {ρ c : X → Site → ℝ} {t : X → ↥D → I}
    (hρ : Continuous ρ) (hc : Continuous c) (ht : Continuous t) :
    Continuous (fun p => profile (ρ p) (c p) (t p)) := by
  apply continuous_pi
  intro x
  by_cases hx : x ∈ D
  · simp only [profile_in _ _ _ hx]
    exact ((continuous_apply x).comp hρ).mul ((continuous_radius _).comp ht)
  · simp only [profile_out _ _ _ hx]
    exact (continuous_apply x).comp hc

theorem continuous_aligned (i j : Fin N) (β : ℝ) (D : Finset Site) :
    Continuous (fun p : Record i j × (↥D → I) => aligned β D (length p.1) p.2) := by
  have hr := (continuous_length i j).comp (continuous_fst (Y := ↥D → I))
  exact ((continuous_mass β D).comp (continuous_profile_param hr hr continuous_snd)).mul
    ((continuous_mass β D).comp (continuous_profile_param hr continuous_const
      (continuous_otherBlock.comp continuous_snd)))

theorem continuous_prediction (i j : Fin N) (β : ℝ) (hf : Continuous F) :
    Continuous (prediction (i := i) (j := j) β D F) := by
  have h (g : Record i j → (↥D → I) → ℝ) (hg : Continuous g.uncurry) :
      Continuous (fun U => ∫ t, g U t ∂prior D) := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := prior D) hg isCompact_univ
  have hp := continuous_aligned i j β D
  exact (h (fun U t => F (scaled U t) * aligned β D (length U) t)
    ((hf.comp (continuous_scaled i j D)).mul hp)).div
      (h (fun U => aligned β D (length U)) hp)
      (fun U => (positive_integral amplitudePrior (continuous_density _ _ _ _ _)
        (density_pos β D (length U) (length U) 0)).ne')

theorem prediction_antitone (hs : D ⊆ Λ) (hb : 0 ≤ β) (U : Record i j)
    (hf : Continuous F) (hm : Monotone F) :
    prediction β Λ (F ∘ read hs) U ≤ prediction β D F U :=
  aligned_antitone hs hb (length_nonneg U)
    (hf.comp ((continuous_scaled i j D).comp (continuous_const.prodMk continuous_id)))
    (hm.comp (scaled_mono U))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
