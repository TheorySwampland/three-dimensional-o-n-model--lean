module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Profile

/-! Conditioning on the exterior signs in the first colour compares its
partition increments to an aligned boundary. In the other colour the
lattice inequality compares with deleting the outside amplitudes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open AxialComparison
open scoped unitInterval

variable {D Λ : Finset Site} {β : ℝ} {ρ c d : Site → ℝ} {u v : ↥D → I}

theorem abs_profile (hρ : 0 ≤ ρ) (hc : ∀ x ∉ D, |c x| ≤ d x) (u : ↥D → I)
    (x : Site) : |profile ρ c u x| ≤ profile ρ d u x := by
  by_cases hx : x ∈ D
  · rw [profile_in _ _ _ hx,profile_in _ _ _ hx,
      abs_of_nonneg (mul_nonneg (hρ x) (radius_nonneg _ _))]
  · rw [profile_out _ _ _ hx,profile_out _ _ _ hx]
    exact hc x hx

private theorem profile_diff (hρ : 0 ≤ ρ) (c d : Site → ℝ) (hu : u ≤ v) (x : Site) :
    |profile ρ c v x - profile ρ c u x| = profile ρ d v x - profile ρ d u x := by
  rw [abs_of_nonneg (sub_nonneg.mpr (profile_mono hρ (le_refl c) hu x))]
  by_cases hx : x ∈ D
  · simp only [profile_in _ _ _ hx]
  · simp only [profile_out _ _ _ hx,sub_self]

private theorem product_diff (hρ : 0 ≤ ρ) (hc : ∀ x ∉ D, |c x| ≤ d x)
    (hu : u ≤ v) (x y : Site) :
    |profile ρ c v x * profile ρ c v y - profile ρ c u x * profile ρ c u y| ≤
      profile ρ d v x * profile ρ d v y - profile ρ d u x * profile ρ d u y := by
  have he (a b c d : ℝ) : a*b - c*d = (a-c)*b + c*(b-d) := by ring
  rw [he,he (profile ρ d v x) (profile ρ d v y)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,profile_diff hρ c d hu]
    exact mul_le_mul_of_nonneg_left (abs_profile hρ hc _ _)
      (sub_nonneg.mpr (profile_mono hρ (le_refl d) hu x))
  · rw [abs_mul,profile_diff hρ c d hu]
    exact mul_le_mul_of_nonneg_right (abs_profile hρ hc _ _)
      (sub_nonneg.mpr (profile_mono hρ (le_refl d) hu y))

theorem signed_profile_ratio (hb : 0 ≤ β) (hρ : 0 ≤ ρ)
    (hc : ∀ x ∉ D, |c x| ≤ d x) (hu : u ≤ v) :
    mass β D (profile ρ c v) * mass β D (profile ρ d u) ≤
      mass β D (profile ρ c u) * mass β D (profile ρ d v) := by
  simp only [mass_eq]
  apply signed_ratio
  · intro e
    rw [coupling,coupling,abs_mul,abs_of_nonneg hb,abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (abs_profile hρ hc _ _) (abs_profile hρ hc _ _)
        (abs_nonneg _) ((abs_nonneg _).trans (abs_profile hρ hc _ _))) hb
  · intro e
    simp only [coupling,← mul_sub,abs_mul,abs_of_nonneg hb]
    exact mul_le_mul_of_nonneg_left (product_diff hρ hc hu _ _) hb

theorem removed_profile_ratio (hb : 0 ≤ β) (hρ : 0 ≤ ρ)
    (hc : 0 ≤ c) (hu : u ≤ v) (Λ : Finset Site) :
    mass β Λ (profile ρ c u) * mass β Λ (profile ρ 0 v) ≤
      mass β Λ (profile ρ c v) * mass β Λ (profile ρ 0 u) := by
  have he := mass_lattice hb Λ (profile_nonneg hρ hc u) (profile_nonneg hρ le_rfl v)
  rw [profile_inf hρ,profile_sup hρ,inf_eq_right.mpr hc,sup_eq_left.mpr hc,
    inf_eq_left.mpr hu,sup_eq_right.mpr hu,mul_comm (mass β Λ (profile ρ 0 u))] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
