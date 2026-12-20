module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PlanarAmplitude

/-! At fixed environment and fixed outer amplitudes, the two sign
partitions give the density of the remaining amplitudes. The larger
region may have a free or an aligned first coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open AxialComparison
open scoped unitInterval

variable {D Λ : Finset Site} {β : ℝ} {ρ c d : Site → ℝ} {u v : ↥D → I}

abbrev prior (D : Finset Site) : Measure (↥D → I) := Measure.pi fun _ => amplitudePrior

def density (β : ℝ) (Λ : Finset Site) (ρ c d : Site → ℝ) (u : ↥D → I) : ℝ :=
  mass β Λ (profile ρ c u) * mass β Λ (profile ρ d (otherBlock u))

def aligned (β : ℝ) (D : Finset Site) (ρ : Site → ℝ) : (↥D → I) → ℝ :=
  density β D ρ ρ 0

theorem density_pos (β : ℝ) (Λ : Finset Site) (ρ c d : Site → ℝ) (u : ↥D → I) :
    0 < density β Λ ρ c d u :=
  mul_pos (mass_pos _ _ _) (mass_pos _ _ _)

theorem continuous_density (β : ℝ) (Λ : Finset Site) (ρ c d : Site → ℝ) :
    Continuous (density (D := D) β Λ ρ c d) :=
  ((continuous_mass β Λ).comp (continuous_profile ρ c)).mul
    ((continuous_mass β Λ).comp ((continuous_profile ρ d).comp continuous_otherBlock))

theorem aligned_block (hb : 0 ≤ β) (D : Finset Site) (hρ : 0 ≤ ρ) :
    BlockPartition (aligned β D ρ) :=
  (profile_block hb D hρ hρ).combine (profile_block hb D hρ le_rfl)

def mean (D : Finset Site) (p F : (↥D → I) → ℝ) : ℝ :=
  (∫ u, F u * p u ∂prior D) / (∫ u, p u ∂prior D)

theorem mean_nonneg {p F : (↥D → I) → ℝ} (hp : ∀ u, 0 ≤ p u) (hf : ∀ u, 0 ≤ F u) :
    0 ≤ mean D p F :=
  div_nonneg (integral_nonneg fun u => mul_nonneg (hf u) (hp u)) (integral_nonneg hp)

theorem mean_le_one {p F : (↥D → I) → ℝ} (hp : Continuous p) (hpos : ∀ u, 0 < p u)
    (hf : Continuous F) (hF : ∀ u, F u ≤ 1) : mean D p F ≤ 1 := by
  rw [mean,div_le_iff₀ (positive_integral amplitudePrior hp hpos),one_mul]
  exact integral_mono ((hf.mul hp).integrable_of_hasCompactSupport (.of_compactSpace _))
    (hp.integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun u => mul_le_of_le_one_left (hpos u).le (hF u))

theorem density_ratio (h : D ⊆ Λ) (hb : 0 ≤ β) (hρ : 0 ≤ ρ)
    (hc : ∀ x ∉ D, |c x| ≤ ρ x) (hd : 0 ≤ d) (hu : u ≤ v) :
    density β Λ ρ c d v * aligned β D ρ u ≤ density β Λ ρ c d u * aligned β D ρ v := by
  unfold aligned density
  rw [mul_mul_mul_comm,mul_mul_mul_comm (mass β Λ (profile ρ c u))]
  exact mul_le_mul (aligned_ratio h hb hρ hc hu)
    (free_ratio h hb hρ hd (antitone_otherBlock hu))
    (mul_nonneg (mass_pos _ _ _).le (mass_pos _ _ _).le)
    (mul_nonneg (mass_pos _ _ _).le (mass_pos _ _ _).le)

theorem mean_le_aligned (h : D ⊆ Λ) (hb : 0 ≤ β) (hρ : 0 ≤ ρ)
    (hc : ∀ x ∉ D, |c x| ≤ ρ x) (hd : 0 ≤ d) {F : (↥D → I) → ℝ}
    (hf : Continuous F) (hm : Monotone F) :
    mean D (density β Λ ρ c d) F ≤ mean D (aligned β D ρ) F :=
  mean_le amplitudePrior (aligned_block hb D hρ) (continuous_density _ _ _ _ _)
    (density_pos _ _ _ _ _) (fun _ _ => density_ratio h hb hρ hc hd) hf hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
