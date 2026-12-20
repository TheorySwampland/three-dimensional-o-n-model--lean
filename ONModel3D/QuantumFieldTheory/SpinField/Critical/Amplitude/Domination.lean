module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Update

/-! Finite integral domination, formula (5) of `continuity/resample.md`.
The comparison remains valid for any absolutely continuous Gibbs
component and after multiplication by a positive projection reading. -/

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

open Filter
open Replacement (Controlled)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : (↥D → I) → ℝ} {H : C(Record i j,ℝ)}

theorem continuous_scaled_fixed (U : Record i j) (D : Finset Site) :
    Continuous (scaled (D := D) U) :=
  continuous_pi fun x =>
    ((continuous_subtypeVal.comp (continuous_apply x)).const_mul (length U x.val ^ 2)).subtype_mk _

private theorem compare_inside (h : i ≠ j) (hb : 0 ≤ β) (hs : D ⊆ Λ)
    (hn : neighborhood D ⊆ Λ) (τ : SpinConfiguration N) (U : ↥Λ → Disc i j) (b : Assignment Λ)
    {a : ℝ} (ha : 0 ≤ a)
    (hf : Continuous F) (hm : Monotone F) (hf0 : ∀ t, 0 ≤ F t) (hf1 : ∀ t, F t ≤ 1) :
    let V := extend τ U
    let p := density (D := Λ) β Λ (length V) (coordinate i τ) (coordinate j τ)
    (∫ t, a * F (scaled V (read hs t)) * p t ∂prior Λ) ≤
      ∫ t, a * (prediction β D F V + magnetic i j β D Λ (sample h τ U t b b)) * p t ∂prior Λ := by
  intro V p
  let f := F ∘ (scaled (D := D) V)
  let g := fun t => prediction β D F V + magnetic i j β D Λ (sample h τ U t b b)
  have hfc : Continuous f := hf.comp (continuous_scaled_fixed V D)
  have hfm : Monotone f := hm.comp (scaled_mono V)
  have hgc : Continuous g :=
    continuous_const.add ((continuous_magnetic i j β D Λ).comp (continuous_sample h τ U b b))
  have hg (t) : mean D (p ∘ put hs t) f ≤ g t :=
    mean_sample h τ U t b b hs hn hb (F := f) hfc hfm (fun _ => hf0 _) (fun _ => hf1 _)
  have H₀ := compare_from_base hs (p := p) (continuous_density β Λ (length V)
    (coordinate i τ) (coordinate j τ)) (density_pos _ _ _ _ _) hfc hgc hg
  simp only [mul_assoc,integral_const_mul]
  exact mul_le_mul_of_nonneg_left H₀ ha

theorem gibbs_comparison (h : i ≠ j) (hb : 0 ≤ β) (hν : IsGibbsState β ν)
    (hn : neighborhood D ⊆ Λ) (hh : ∀ U, 0 ≤ H U)
    (hf : Continuous F) (hm : Monotone F) (hf0 : ∀ t, 0 ≤ F t) (hf1 : ∀ t, F t ≤ 1) :
    (∫ ξ, H (pr i j ξ) * F (window D i ξ) ∂ν.toMeasure) ≤
      ∫ ξ, H (pr i j ξ) * (prediction β D F (pr i j ξ) + magnetic i j β D Λ ξ) ∂ν.toMeasure := by
  have hs := (subset_neighborhood D).trans hn
  have ha : Continuous fun ξ => H (pr i j ξ) * F (window D i ξ) :=
    (H.continuous.comp (continuous_pr i j)).mul (hf.comp (continuous_window _ _))
  have hg : Continuous fun ξ =>
      H (pr i j ξ) * (prediction β D F (pr i j ξ) + magnetic i j β D Λ ξ) :=
    (H.continuous.comp (continuous_pr i j)).mul
      (((continuous_prediction i j β hf).comp (continuous_pr i j)).add (continuous_magnetic _ _ _ _ _))
  refine gibbs_le_of_circle (Λ := Λ) h hν ha hg fun τ U => ?_
  let V := extend τ U
  let f := F ∘ (scaled (D := D) V)
  let b : Assignment Λ := fun _ => true
  let g := fun t => prediction β D F V + magnetic i j β D Λ (sample h τ U t b b)
  refine circle_compare h τ U ha hg
    (A := fun t => H V * f (read hs t)) (B := fun t => H V * g t) ?_ ?_ ?_
  · intro t a c
    rw [pr_sample,window_sample h hs]
    rfl
  · intro t a c
    rw [pr_sample,magnetic_sample h τ U t a c β D b b]
  · exact compare_inside h hb hs hn τ U b (hh V) hf hm hf0 hf1

theorem dominated (h : i ≠ j) (hb : 0 < β) (hzero : spontaneousMagnetization N β = 0)
    (hν : Controlled β ν) (hh : ∀ U, 0 ≤ H U)
    (hf : Continuous F) (hm : Monotone F) (hf0 : ∀ t, 0 ≤ F t) (hf1 : ∀ t, F t ≤ 1) :
    (∫ ξ, H (pr i j ξ) * F (window D i ξ) ∂ν.toMeasure) ≤
      ∫ ξ, H (pr i j ξ) * prediction β D F (pr i j ξ) ∂ν.toMeasure := by
  let A ξ := H (pr i j ξ) * prediction β D F (pr i j ξ)
  have ha : Continuous A := (H.continuous.comp (continuous_pr i j)).mul
    ((continuous_prediction i j β hf).comp (continuous_pr i j))
  have ht := ((tendsto_magnetic hν hb hzero i j D).const_mul ‖H‖).const_add
    (∫ ξ, A ξ ∂ν.toMeasure)
  rw [mul_zero,add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop (neighborhood D)] with Λ hΛ
  refine (gibbs_comparison h hb.le hν.1 hΛ hh hf hm hf0 hf1).trans ?_
  have hg := continuous_magnetic i j β D Λ
  have h₁ : Integrable A ν.toMeasure := ha.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₂ : Integrable (fun ξ => ‖H‖ * magnetic i j β D Λ ξ) ν.toMeasure :=
    (hg.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₃ : Integrable (fun ξ => H (pr i j ξ) *
      (prediction β D F (pr i j ξ) + magnetic i j β D Λ ξ)) ν.toMeasure :=
    ((H.continuous.comp (continuous_pr i j)).mul
      (((continuous_prediction i j β hf).comp (continuous_pr i j)).add hg)
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_const_mul,← integral_add h₁ h₂]
  refine integral_mono h₃ (h₁.add h₂) fun ξ => ?_
  simp only [mul_add,A]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (H.norm_coe_le_norm _)) (magnetic_nonneg i j hb.le D Λ ξ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
