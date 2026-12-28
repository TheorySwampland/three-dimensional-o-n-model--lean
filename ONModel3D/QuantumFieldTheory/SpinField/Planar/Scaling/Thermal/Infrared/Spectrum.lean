module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Source
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The spectral inputs live on actual cluster laws. Neither continuity
of the energy nor its values at finite magnifications are postulated. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Critical Critical.Interaction Filter Infrared

namespace Infrared

/-- The signed radial expansion on each limiting law in its own
magnetic dimension. Only the lower bounds for the two overlaps, the
remainder norm and the gap are uniform. -/
def Spectrum (P : FieldLaw 2) (G : ℝ → ℝ) (E : FieldLaw 2 → ℝ)
    (H A : Dipole) (α : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∃ D : ℝ, ∀ Q ∈ cluster P G, ∀ Δ : ℝ, Scales Q Δ →
    ∃ x y, c ≤ x ∧ c ≤ y ∧ Radial Q H A Δ (E Q) α x y D

variable {P : FieldLaw 2} {G d : ℝ → ℝ} {E : FieldLaw 2 → ℝ} {H A : Dipole} {α η : ℝ}

/-- Control the upper coefficient by the unit-scale reading and the
remainder norm. This avoids a uniform bound on the leading coefficient. -/
theorem Spectrum.continuousOn (h : Spectrum P G E H A α) (hα : 0 < α)
    (ho : Reheat.Orbit P G η) (hs : ∀ Q ∈ cluster P G, ∃ Δ : ℝ, Scales Q Δ) :
    ContinuousOn E (cluster P G) := by
  let F (k : ℕ) (Y : FieldLaw 2) := covariance Y (Reheat.profile Y) H A 1 (2^k)
  have hf (k : ℕ) : ContinuousOn (F k) (cluster P G) :=
    ho.continuousOn_covariance (ho.extracts hs) H A zero_lt_one (by positivity)
  obtain ⟨c, hc, D, hR⟩ := h
  have ha := half_pos (mul_pos hc hc)
  refine continuousOn_energy ha ((hf 0).add (continuousOn_const (c := D + c*c/2))) hf ?_
  have ht := ((tendsto_rpow_neg_atTop (show 0 < 4*α by positivity)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))).mul_const D
  rw [zero_mul] at ht
  filter_upwards [ht.eventually_lt_const ha] with k hk Y hY
  obtain ⟨Δ, hΔ⟩ := hs _ hY
  obtain ⟨x, y, hx, hy, hr⟩ := hR _ hY Δ hΔ
  have he (j : ℕ) : |((2:ℝ)^j)^(E Y) * F j Y - x*y| ≤ ((2:ℝ)^j)^(-(4*α)) * D := by
    have heq : F j Y = covariance Y (fun t => t^(-2*Δ)) H A 1 (2^j) := by
      unfold F covariance
      rw [ho.power hY hΔ _ zero_lt_one, ho.power hY hΔ _ (show (0 : ℝ) < 2^j by positivity)]
    rw [heq]
    exact hr.error j
  have he₀ := (abs_le.mp (he 0)).1
  simp only [pow_zero, Real.one_rpow, one_mul] at he₀
  obtain ⟨hl, hu⟩ := abs_lt.mp ((he k).trans_lt hk)
  constructor
  · linarith only [hl, mul_le_mul hx hy hc.le (hc.le.trans hx)]
  · rw [Pi.add_apply]
    linarith only [he₀, hu]

/-- The selected moving energies need only agree at the endpoints. -/
theorem Spectrum.coupled (h : Spectrum P G E H A α)
    (he : ∀ (s : ℕ → ℝ) (Y : FieldLaw 2) (Δ e : ℝ),
      Limit P G d s Y Δ e → Scales Y Δ ∧ e = E Y) :
    Coupled P G d H A α := by
  obtain ⟨c, hc, D, hR⟩ := h
  refine ⟨c, hc, D, fun s Y Δ e hl => ?_⟩
  obtain ⟨hs, rfl⟩ := he s Y Δ e hl
  exact hR Y ⟨s, hl.large, hl.field.1⟩ Δ hs

end Infrared

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
