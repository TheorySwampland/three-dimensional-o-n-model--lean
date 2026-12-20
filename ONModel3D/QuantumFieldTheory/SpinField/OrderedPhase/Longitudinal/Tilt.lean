module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Background

/-! An arbitrary signed linear tilt acts independently on the transverse
site weights. The nonnegative coefficients of the variance comparison
are kept separate from the signed coefficients of the tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory ProbabilityTheory QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open Critical.Charge
open Critical.Charge.Needle (probe)
open Critical.Activation (admissible_mul weight_mul multiplier projected)
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {T : Type} {g : T → Transverse i j → ℝ}

def probeTilt (g : T → Transverse i j → ℝ) (d : Transverse i j) (b : T → ℝ) (s : ℝ) :
    T → Transverse i j → ℝ :=
  g * fun u x => Real.exp (s * b u * ⟪d,x⟫_ℝ)

theorem probeTilt_apply (d : Transverse i j) (b : T → ℝ) (s : ℝ) (u : T) (x : Transverse i j) :
    probeTilt g d b s u x = g u x * Real.exp (s * b u * ⟪d,x⟫_ℝ) := rfl

theorem admissible_probeTilt (hg : IsChargeWeight i j g) (d : Transverse i j)
    (b : T → ℝ) (s : ℝ) : IsChargeWeight i j (probeTilt g d b s) := by
  refine admissible_mul hg ⟨fun u => ?_, fun _ _ _ => Real.exp_pos _, fun u => ?_⟩
  · exact ((continuous_const.inner (𝕜 := ℝ) continuous_id).const_mul (s * b u)).rexp.continuousOn
  · refine ⟨convex_closedBall _ _, ?_⟩
    intro x _ y _ a c _ _ _
    simp only [Real.log_exp, inner_add_right, real_inner_smul_right, smul_eq_mul]
    exact le_of_eq (by ring)

variable [AddCommGroup T] [Fintype T]

theorem chargeWeight_probeTilt (β : ℝ) (π : Site →+ T) (d : Transverse i j)
    (b : T → ℝ) (s : ℝ) (η : T → Spin N) :
    chargeWeight β π i j (probeTilt g d b s) η =
      Real.exp (s * ∑ u, b u * probe d u η) * chargeWeight β π i j g η := by
  rw [probeTilt, weight_mul, Finset.mul_sum, Real.exp_sum]
  simp only [multiplier, projected, probe, mul_assoc]

theorem tilted_backgroundLaw (β : ℝ) (π : Site →+ T) (hg : IsChargeWeight i j g)
    (d : Transverse i j) (b : T → ℝ) (s : ℝ) :
    (backgroundLaw β π hg).toMeasure.tilted (fun η => s * ∑ u, b u * probe d u η) =
      (backgroundLaw β π (admissible_probeTilt hg d b s)).toMeasure := by
  have hi : Integrable (fun η => Real.exp (Real.log (chargeWeight β π i j g η))) (spinProduct N T) := by
    simp only [Real.exp_log (hg.weight_pos β π _)]
    exact (hg.continuous_weight β π).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [backgroundLaw, ProbabilityMeasure.coe_mk, tilted_tilted hi]
  apply tilted_congr
  filter_upwards with η
  rw [Pi.add_apply, chargeWeight_probeTilt, Real.log_mul (Real.exp_pos _).ne'
    (hg.weight_pos β π η).ne', Real.log_exp, add_comm]

theorem variance_tilted_background_le (hij : i ≠ j) (hβ : 0 ≤ β) (π : Site →+ T)
    (hg : IsChargeWeight i j g) (d : Transverse i j) (hd : ‖d‖ = 1)
    (h : T → ℝ) (hh : ∀ u, 0 ≤ h u) (b : T → ℝ) (s : ℝ) :
    let ρ := (backgroundLaw β π hg).toMeasure.tilted (fun η => s * ∑ u, b u * probe d u η)
    variance (fun η => ∑ u, h u * probe d u η) ρ ≤ ∫ η, (∑ u, h u * (η u).val i)^2 ∂ρ := by
  dsimp only
  rw [tilted_backgroundLaw]
  exact variance_backgroundLaw_le hij hβ π (admissible_probeTilt hg d b s) d hd h hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
