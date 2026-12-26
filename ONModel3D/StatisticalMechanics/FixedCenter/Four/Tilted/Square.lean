module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted.Cost

/-! The doubled real tilt controls the square of the full mesh likelihood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted

open Finset MeasureTheory PhaseDiagram Moderate LeeYang
open Four.Stream
open Large.Plane (localRatio)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E) (t : E → ℝ)

variable {t}

theorem integrable_density (ht : ∀ e, |t e| ≤ 1) (hΔ : 0 < Δ)
    (hb : Endpoint.cost 1 * (m*Δ) ≤ 1/(16*G.β)) : Integrable (density G t Δ) (G.law m Δ) :=
  (integrable_weight G ht hΔ hb).div_const _

theorem integral_density (ht : ∀ e, |t e| ≤ 1) (hΔ : 0 < Δ)
    (hb : Endpoint.cost 1 * (m*Δ) ≤ 1/(16*G.β)) :
    (∫ ω, density G t Δ ω ∂G.law m Δ) = 1 := by
  simp only [density,MeasureTheory.integral_div,integral_weight G ht hΔ hb,
    div_self (mass_pos G t).ne']

theorem square (ht : ∀ e, |2*t e| ≤ 1) (hΔ : 0 < Δ)
    (hb : Endpoint.cost 1 * (m*Δ) ≤ 1/(16*G.β)) :
    Integrable (fun ω => density G t Δ ω ^ 2) (G.law m Δ) ∧
    (∫ ω, density G t Δ ω ^ 2 ∂G.law m Δ) ≤ Real.exp (gain G (fun e => 2*t e)) := by
  have hi := integrable_weight G (t := fun e => 2*t e) ht hΔ hb
  have hs : Integrable (fun ω => density G t Δ ω ^ 2) (G.law m Δ) :=
    hi.mono_nonneg ((measurable_density G t m Δ).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ (density_sq G t hΔ))
  rw [exp_gain, ← integral_weight G (t := fun e => 2*t e) ht hΔ hb]
  exact ⟨hs, integral_mono hs hi (density_sq G t hΔ)⟩

theorem square_le {u : ℝ} (hu : 2*u ≤ 1) (ht : ∀ e, |t e| ≤ u)
    (hΔ : 0 < Δ) (hb : Endpoint.cost 1 * (m*Δ) ≤ 1/(16*G.β)) :
    Integrable (fun ω => density G t Δ ω ^ 2) (G.law m Δ) ∧
    (∫ ω, density G t Δ ω ^ 2 ∂G.law m Δ) ≤ Real.exp (4*Fintype.card E*G.β*u^2) := by
  have hh : ∀ e, |2*t e| ≤ 2*u := fun e => by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (ht e) (by norm_num)
  obtain ⟨hi,h⟩ := square G (t := t) (fun e => (hh e).trans hu) hΔ hb
  refine ⟨hi,h.trans (Real.exp_le_exp.mpr ?_)⟩
  exact (gain_le G (fun e => 2*t e) hu hh).trans_eq (by ring)

theorem relative (ht : ∀ e, |2*t e| ≤ 1) (hΔ : 0 < Δ)
    (hb : Endpoint.cost 1 * (m*Δ) ≤ 1/(16*G.β)) :
    Five.Change.Relative (law G t m Δ) (G.law m Δ) (density G t Δ) := by
  have hm := measurable_density G t m Δ
  have := probability G (Lifted.half_field t ht) hΔ hb
  refine ⟨hm.aemeasurable,rfl,?_⟩
  have hi : Integrable (weight G t Δ) (law G t m Δ) := by
    rw [integrable G t hΔ]
    simpa only [density,div_mul_eq_mul_div,← sq,weight] using
      (Lifted.integrable_ratio_sq G t hΔ
        (Endpoint.integrable_boost G (u := fun e => 2*t e) ht hΔ hb)).div_const (mass G t)
  have hl : Integrable (fun ω => Real.log (weight G t Δ ω)) (law G t m Δ) :=
    hi.mono_nonneg (measurable_weight G t m Δ).log.aestronglyMeasurable
      (ae_of_all _ fun ω => Real.log_nonneg (weight_ge G t hΔ ω))
      (ae_of_all _ fun ω => Real.log_le_self (weight_pos G t hΔ ω).le)
  simp only [density,Real.log_div (weight_pos G t hΔ _).ne' (mass_pos G t).ne']
  exact hl.sub (integrable_const _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted
end
