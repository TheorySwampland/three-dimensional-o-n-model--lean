module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Projection

/-! The magnetic error is unchanged by the choice of hidden signs.
On a controlled Gibbs state its mean vanishes along finite exhaustions. -/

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

open Replacement (plusMag continuous_plusMag Controlled)
open Filter
open scoped Topology

def magnetic (i j : Fin N) (β : ℝ) (D Λ : Finset Site) (τ : SpinConfiguration N) : ℝ :=
  errorFactor β D * ((∑ x ∈ neighborhood D, plusMag (axis i) β Λ τ x) +
    ∑ x ∈ neighborhood D, plusMag (axis j) β Λ τ x)

theorem continuous_magnetic (i j : Fin N) (β : ℝ) (D Λ : Finset Site) :
    Continuous (magnetic i j β D Λ) :=
  ((continuous_finsetSum _ (fun x _ => continuous_plusMag (axis i) β Λ x)).add
    (continuous_finsetSum _ (fun x _ => continuous_plusMag (axis j) β Λ x))).const_mul _

theorem magnetic_nonneg (i j : Fin N) (hb : 0 ≤ β) (D Λ : Finset Site)
    (τ : SpinConfiguration N) : 0 ≤ magnetic i j β D Λ τ :=
  mul_nonneg (by unfold errorFactor; positivity) (add_nonneg
    (Finset.sum_nonneg fun _ _ => Replacement.plusMag_nonneg _ hb _ _ _)
    (Finset.sum_nonneg fun _ _ => Replacement.plusMag_nonneg _ hb _ _ _))

theorem tendsto_magnetic {ν : ProbabilityMeasure (SpinConfiguration N)}
    (hν : Controlled β ν) (hb : 0 < β) (hm : spontaneousMagnetization N β = 0)
    (i j : Fin N) (D : Finset Site) :
    Tendsto (fun Λ => ∫ τ, magnetic i j β D Λ τ ∂ν.toMeasure) atTop (𝓝 0) := by
  have ht := ((hν.tendsto_sum_plusMag hb hm (axis i) (neighborhood D)).add
    (hν.tendsto_sum_plusMag hb hm (axis j) (neighborhood D))).const_mul (errorFactor β D)
  rw [add_zero,mul_zero] at ht
  refine ht.congr' (Eventually.of_forall fun Λ => ?_)
  have hi (k : Fin N) : Integrable (fun τ => ∑ x ∈ neighborhood D, plusMag (axis k) β Λ τ x)
      ν.toMeasure := (continuous_finsetSum _ fun x _ =>
    continuous_plusMag (axis k) β Λ x).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [magnetic,integral_const_mul,integral_add (hi i) (hi j)]

theorem plusMag_congr {τ ξ : SpinConfiguration N}
    (he : ∀ x, |coordinate i τ x| = |coordinate i ξ x|) (β : ℝ) (Λ : Finset Site) (x : Site) :
    plusMag (axis i) β Λ τ x = plusMag (axis i) β Λ ξ x := by
  have h (y : Site) : height (axis i) (Replacement.positive (axis i) τ y) =
      height (axis i) (Replacement.positive (axis i) ξ y) := by
    rw [Replacement.positive,Replacement.positive,Replacement.height_abs,Replacement.height_abs,
      height_axis,height_axis]
    exact he y
  simp only [plusMag,Replacement.chance_eq h]

theorem profile_height {ρ : Site → ℝ} (hρ : 0 ≤ ρ) {τ ξ : SpinConfiguration N}
    {t : ↥Λ → I} {b : Assignment Λ}
    (he : coordinate i ξ = value (profile ρ (coordinate i τ) t) b)
    (x : Site) (hx : x ∈ Λ) :
    profile ρ (coordinate i τ) t x = |height (axis i) (ξ x)| := by
  rw [height_axis]
  change _ = |coordinate i ξ x|
  rw [he,value,abs_mul,Replacement.abs_signAt,mul_one,profile_in _ _ _ hx,
    abs_of_nonneg (mul_nonneg (hρ _) (radius_nonneg _ _))]


variable (h : i ≠ j) (τ : SpinConfiguration N) (U : ↥Λ → Disc i j)
  (t : ↥Λ → I) (b c : Assignment Λ)

theorem magnetic_sample (β : ℝ) (D : Finset Site) (a d : Assignment Λ) :
    magnetic i j β D Λ (sample h τ U t b c) = magnetic i j β D Λ (sample h τ U t a d) := by
  have h₁ (x) : |coordinate i (sample h τ U t b c) x| = |coordinate i (sample h τ U t a d) x| := by
    simp only [first_sample,value,abs_mul,Replacement.abs_signAt]
  have h₂ (x) : |coordinate j (sample h τ U t b c) x| = |coordinate j (sample h τ U t a d) x| := by
    simp only [second_sample,value,abs_mul,Replacement.abs_signAt]
  simp only [magnetic,plusMag_congr h₁,plusMag_congr h₂]

theorem mean_sample (hs : D ⊆ Λ) (hn : neighborhood D ⊆ Λ) (hb : 0 ≤ β)
    {F : (↥D → I) → ℝ} (hf : Continuous F) (hm : Monotone F)
    (hf0 : ∀ v, 0 ≤ F v) (hf1 : ∀ v, F v ≤ 1) :
    let ρ := length (extend τ U)
    mean D (density β Λ ρ (coordinate i τ) (coordinate j τ) ∘ put hs t) F ≤
      mean D (aligned β D ρ) F + magnetic i j β D Λ (sample h τ U t b c) := by
  have ho (k : Fin N) (x : Site) (hx : x ∉ Λ) :
      coordinate k τ x = height (axis k) (sample h τ U t b c x) := by
    rw [height_axis,sample_out _ _ _ _ _ _ hx]
    rfl
  have hρ := length_nonneg (extend τ U)
  exact compare_base hs hn hb hρ (length_le _) (abs_coordinate _ _) (abs_coordinate _ _)
    (signComparison_of_height hb hn (profile_height hρ (first_sample h τ U t b c)) (ho i))
    (signComparison_of_height hb hn (profile_height hρ (second_sample h τ U t b c)) (ho j))
    hf hm hf0 hf1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
