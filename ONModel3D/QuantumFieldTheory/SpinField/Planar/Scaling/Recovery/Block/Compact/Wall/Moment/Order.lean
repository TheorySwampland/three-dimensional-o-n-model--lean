module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Wall.Moment.Ratio

/-! The positive part of the difference is itself a continuous
observation on the same two supports. Its square therefore detects
every failure of the product bound outside a null set. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Wall

open MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Stress.Fixed.Gap.Fourth (ratio ratio_continuous ratio_support)
local notation "Ω" => SpinConfiguration 2

variable {ν η θ : ProbabilityMeasure Ω} {A D : Finset Site} {K L : Ω × Ω → ℝ} {C : ℝ}

private theorem order (μ : Measure (Ω × Ω)) [IsFiniteMeasure μ] (hk : Continuous K)
    (hl : Continuous L)
    (h : (∫ p, K p * max (K p - L p) 0 ∂μ) ≤ ∫ p, L p * max (K p - L p) 0 ∂μ) :
    ∀ᵐ p ∂μ, K p ≤ L p := by
  let P (p : Ω × Ω) := max (K p - L p) 0
  have hp : Continuous P := (hk.sub hl).max continuous_const
  have hi : Integrable (fun p => K p * P p) μ :=
    (hk.mul hp).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun p => L p * P p) μ :=
    (hl.mul hp).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (p) : (P p)^2 = K p * P p - L p * P p := by
    rw [sq,← sub_mul]
    rcases le_total (K p - L p) 0 with h'|h'
    · simp [P,max_eq_right h']
    simp [P,max_eq_left h']
  have hg : (∫ p, (P p)^2 ∂μ) ≤ 0 := by
    simp_rw [he]
    rw [integral_sub hi hj]
    exact sub_nonpos.mpr h
  have hz := (integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg (P p))
    ((hp.pow 2).integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _))).mp
      (le_antisymm hg (integral_nonneg fun _ => sq_nonneg _))
  filter_upwards [hz] with p hp'
  have hm : P p = 0 := sq_eq_zero_iff.mp hp'
  exact sub_nonpos.mp ((le_max_left _ _).trans hm.le)

theorem Edge.dominated (hK : Edge ν A D K)
    (ha : ResamplesWindow betaChi A ν)
    (hb : ResamplesWindow betaChi (neighborhood D \ D) ν)
    (hη : ResamplesWindow betaChi A η)
    (hθ : ResamplesWindow betaChi (neighborhood D \ D) θ)
    (hu : ∀ F : Ω → Ω → ℝ, Continuous F.uncurry → (∀ σ τ, 0 ≤ F σ τ) →
      (∀ τ, DependsOn (fun σ => F σ τ) (A : Set Site)) →
      (∀ σ, DependsOn (F σ) ((neighborhood D \ D : Finset Site) : Set Site)) →
      (∫ σ, F σ σ ∂ν.toMeasure) ≤ C * ∫ σ, ∫ τ, F σ τ ∂θ.toMeasure ∂η.toMeasure) :
    ∀ᵐ q ∂ν.toMeasure.prod ν.toMeasure,
      K q ≤ C * (ratio A ν η q.1 * ratio (neighborhood D \ D) ν θ q.2) := by
  let B := neighborhood D \ D
  let L (q : Ω × Ω) := C * (ratio A ν η q.1 * ratio B ν θ q.2)
  let P (q : Ω × Ω) := max (K q - L q) 0
  have hl : Continuous L := continuous_const.mul
    (((ratio_continuous A ν η).comp continuous_fst).mul
      ((ratio_continuous B ν θ).comp continuous_snd))
  have hp : Continuous P := (hK.continuous.sub hl).max continuous_const
  have hn (q) : 0 ≤ P q := le_max_right _ _
  have h₁ (τ) : DependsOn (fun σ => P (σ,τ)) (A : Set Site) := by
    intro σ σ' he
    dsimp only [P,L]
    rw [show K (σ,τ) = K (σ',τ) from hK.left τ he, ratio_support A ν η he]
  have h₂ (σ) : DependsOn (fun τ => P (σ,τ)) (B : Set Site) := by
    intro τ τ' he
    dsimp only [P,L]
    rw [show K (σ,τ) = K (σ,τ') from hK.right σ he, ratio_support B ν θ he]
  refine order _ hK.continuous hl ?_
  have hh := hu (Function.curry P) hp (fun _ _ => hn _) h₁ h₂
  change (∫ σ, P (σ,σ) ∂ν.toMeasure) ≤ C *
    ∫ σ, ∫ τ, P (σ,τ) ∂θ.toMeasure ∂η.toMeasure at hh
  rw [integral hK.joint hp hn h₁ h₂, ratio_pair ha hb hη hθ hp h₁ h₂,
    ← integral_const_mul] at hh
  simp only [← mul_assoc] at hh
  simpa only [L,P,B,← mul_assoc] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Wall
