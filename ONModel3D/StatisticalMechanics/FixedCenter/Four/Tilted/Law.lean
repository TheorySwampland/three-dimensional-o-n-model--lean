module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted.Mass
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift.Entropy

/-! The positive law of the mesh tilted by the first plane, before resampling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted

open Finset MeasureTheory PhaseDiagram Moderate LeeYang
open Four.Stream
open Large.Plane (localRatio)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E) (t : E → ℝ)

def density (Δ : ℝ) (ω : World N V E m) := weight G t Δ ω / mass G t

def law (m : ℕ) (Δ : ℝ) :=
  (G.law m Δ).withDensity fun ω => ENNReal.ofReal (density G t Δ ω)

theorem measurable_weight (m : ℕ) (Δ : ℝ) : Measurable (weight G t (m := m) Δ) :=
  (Lifted.measurable_ratio G t m Δ).comp (Convert.continuous_path G m Δ).measurable

theorem measurable_density (m : ℕ) (Δ : ℝ) : Measurable (density G t (m := m) Δ) :=
  (measurable_weight G t m Δ).div_const _

theorem weight_ge (hΔ : 0 < Δ) (ω : World N V E m) : 1 ≤ weight G t Δ ω :=
  Lifted.ratio_one G t hΔ _

theorem weight_pos (hΔ : 0 < Δ) (ω : World N V E m) : 0 < weight G t Δ ω :=
  zero_lt_one.trans_le (weight_ge G t hΔ ω)

theorem density_pos (hΔ : 0 < Δ) (ω : World N V E m) : 0 < density G t Δ ω :=
  div_pos (weight_pos G t hΔ ω) (mass_pos G t)

theorem density_le (hΔ : 0 < Δ) (ω : World N V E m) : density G t Δ ω ≤ weight G t Δ ω :=
  div_le_self (weight_pos G t hΔ ω).le (mass_ge G t)

theorem density_sq (hΔ : 0 < Δ) (ω : World N V E m) :
    density G t Δ ω ^ 2 ≤ weight G (fun e => 2*t e) Δ ω :=
  (pow_le_pow_left₀ (density_pos G t hΔ ω).le (density_le G t hΔ ω) 2).trans
    (Lifted.ratio_sq G t hΔ _)

theorem integral (hΔ : 0 < Δ) (F : World N V E m → ℝ) :
    (∫ ω, F ω ∂law G t m Δ) = ∫ ω, density G t Δ ω * F ω ∂G.law m Δ := by
  rw [law, integral_withDensity_eq_integral_toReal_smul (measurable_density G t m Δ).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_pos G t hΔ _).le,smul_eq_mul]

theorem integrable (hΔ : 0 < Δ) (F : World N V E m → ℝ) :
    Integrable F (law G t m Δ) ↔ Integrable (fun ω => density G t Δ ω * F ω) (G.law m Δ) := by
  rw [law, integrable_withDensity_iff_integrable_smul' (measurable_density G t m Δ).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_pos G t hΔ _).le,smul_eq_mul]

theorem integral_div (hΔ : 0 < Δ) (F : World N V E m → ℝ) :
    (∫ ω, F ω ∂law G t m Δ) = (∫ ω, weight G t Δ ω * F ω ∂G.law m Δ) / mass G t := by
  rw [integral G t hΔ,← MeasureTheory.integral_div]
  simp only [density,div_mul_eq_mul_div]

variable {t}

theorem integrable_weight (ht : ∀ e, |t e| ≤ 1) (hΔ : 0 < Δ)
    (hb : Endpoint.cost 1 * (m*Δ) ≤ 1/(16*G.β)) : Integrable (weight G t Δ) (G.law m Δ) :=
  Lifted.integrable_ratio G t hΔ (Endpoint.integrable_boost G ht hΔ hb)

theorem probability (ht : ∀ e, |t e| ≤ 1) (hΔ : 0 < Δ)
    (hb : Endpoint.cost 1 * (m*Δ) ≤ 1/(16*G.β)) : IsProbabilityMeasure (law G t m Δ) := by
  have hi : Integrable (density G t Δ) (G.law m Δ) := (integrable_weight G ht hΔ hb).div_const _
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => (density_pos G t hΔ ω).le)]
  simp only [density,MeasureTheory.integral_div,integral_weight G ht hΔ hb,
    div_self (mass_pos G t).ne',ENNReal.ofReal_one]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted
end
