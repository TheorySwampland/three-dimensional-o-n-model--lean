module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Split

/-! The conditional mean is compared at each base amplitude and
then integrated with the original density. This also allows the
comparison error to depend on the base amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open AxialComparison
open scoped unitInterval

variable {S D Λ : Finset Site} {β : ℝ} {ρ c d : Site → ℝ}
  {F : (↥D → I) → ℝ} {p G : (↥Λ → I) → ℝ}

theorem put_put {A : Type} (h : D ⊆ Λ) (u : ↥Λ → A) (v t : ↥D → A) :
    put h (put h u v) t = put h u t := by
  funext x
  by_cases hx : x.val ∈ D <;> simp [put,hx]

theorem compare_from_base (h : D ⊆ Λ) (hp : Continuous p) (hpos : ∀ u, 0 < p u)
    (hf : Continuous F) (hg : Continuous G)
    (hc : ∀ u, mean D (p ∘ put h u) F ≤ G u) :
    (∫ u, F (read h u) * p u ∂prior Λ) ≤ ∫ u, G u * p u ∂prior Λ := by
  refine integral_compare h ((hf.comp (continuous_read h)).mul hp) (hg.mul hp) fun u => ?_
  let q := p ∘ put h u
  have hq : Continuous q := hp.comp (continuous_put h u)
  have hqe (v : ↥D → I) : mean D q F ≤ G (put h u v) := by
    simpa only [q,Function.comp_def,put_put] using hc (put h u v)
  have hq0 : 0 < ∫ v, q v ∂prior D := positive_integral amplitudePrior hq (fun _ => hpos _)
  simp only [read_put]
  have hh := integral_mono (μ := prior D)
    ((hq.const_mul (mean D q F)).integrable_of_hasCompactSupport (.of_compactSpace _))
    (((hg.comp (continuous_put h u)).mul hq).integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun v => mul_le_mul_of_nonneg_right (hqe v) (hpos _).le)
  rw [integral_const_mul,mean,div_mul_cancel₀ _ hq0.ne'] at hh
  exact hh

theorem profile_bound (hρ : 0 ≤ ρ) (hc : ∀ x ∉ Λ, |c x| ≤ ρ x)
    (u : ↥Λ → I) (x : Site) : |profile ρ c u x| ≤ ρ x := by
  by_cases hx : x ∈ Λ
  · rw [profile_in _ _ _ hx,abs_of_nonneg (mul_nonneg (hρ _) (radius_nonneg _ _))]
    exact mul_le_of_le_one_right (hρ _) (Real.sqrt_le_one.mpr (unitInterval.le_one _))
  · rw [profile_out _ _ _ hx]
    exact hc x hx

theorem mean_volume (h : D ⊆ Λ) (hb : 0 ≤ β) (hρ : 0 ≤ ρ)
    (hc : ∀ x ∉ Λ, |c x| ≤ ρ x) (hd : 0 ≤ d) (hf : Continuous F) (hm : Monotone F) :
    mean Λ (density β Λ ρ c d) (F ∘ read h) ≤ mean D (aligned β D ρ) F := by
  have hp : Continuous (density (D := Λ) β Λ ρ c d) := continuous_density _ _ _ _ _
  have hpos := density_pos (D := Λ) β Λ ρ c d
  rw [mean,div_le_iff₀ (positive_integral amplitudePrior hp hpos),← integral_const_mul]
  refine compare_from_base h hp hpos hf continuous_const fun u => ?_
  simp only [Function.comp_def,density_put]
  exact mean_le_aligned h hb hρ (fun x _ => profile_bound hρ hc u x)
    (profile_nonneg hρ hd (otherBlock u)) hf hm

theorem aligned_antitone (h : D ⊆ Λ) (hb : 0 ≤ β) (hρ : 0 ≤ ρ)
    (hf : Continuous F) (hm : Monotone F) :
    mean Λ (aligned β Λ ρ) (F ∘ read h) ≤ mean D (aligned β D ρ) F :=
  mean_volume h hb hρ (fun x _ => (abs_of_nonneg (hρ x)).le) le_rfl hf hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
