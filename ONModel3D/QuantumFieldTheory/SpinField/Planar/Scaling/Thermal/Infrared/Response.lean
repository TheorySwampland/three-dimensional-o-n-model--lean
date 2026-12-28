module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Propagation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Mass

/-! The spectral input for the heating contradiction from four-point
crossing, radial dipoles and recovery on fine lattice diagonals. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Critical Critical.Interaction Filter Infrared

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
  {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}
  {G : ℝ → ℝ} {H A : Dipole} {α η : ℝ} {E : FieldLaw 2 → ℝ}

/-- Both spectral thresholds are consequences of the same four-point
resolution. The upper cutoff for the variable dyadic weights and the
strict margin for the free-box recursion need no separate hypotheses. -/
theorem HeatedLimit.spectral (h : HeatedLimit ν S p T q u Q P)
    (hS : IsRawField S) (hT : Tendsto T atTop atTop) (hq : 0 < q)
    (ho : Reheat.Orbit P G η) (hs : ∀ Y ∈ Infrared.cluster P G, ∃ Δ : ℝ, Scales Y Δ)
    (hH : H.Admissible) (hi : H.Inside) (hα : 0 < α) (hα' : α ≤ 1/4000)
    (hR : Spectrum P G E H A α)
    (hc : ∀ Y ∈ Infrared.cluster P G, ∀ Δ : ℝ, Scales Y Δ → Channel Y Δ (E Y))
    (ht : ComparisonAtScale (h.lattice hS) P G E H)
    (hr : ∀ d : ℝ → ℝ, (∀ (s : ℕ → ℝ) (Y : FieldLaw 2) (Δ e : ℝ),
      Limit P G d s Y Δ e → Scales Y Δ ∧ e = E Y) →
        Recovery (h.lattice hS) P G d H A α) :
    Reheat.Spectral (h.lattice hS) P G H A := by
  have hm (Y) (hY : Y ∈ Infrared.cluster P G) (Δ : ℝ) (hΔ : Scales Y Δ) :=
    lt_min_iff.mp (h.margin hS hT hq.le ho hY hΔ (hc Y hY Δ hΔ))
  obtain ⟨D, _, hD⟩ := h.initial hS hT hq hH hi ho
  refine ⟨α, E, hα, hR, fun Y hY => ?_, fun d hd => ⟨ht.transfer hD ?_ hd, hr d hd⟩⟩
  · obtain ⟨Δ, hΔ⟩ := hs Y hY
    linarith only [(hm Y hY Δ hΔ).2]
  · intro Y hY Δ hΔ
    linarith only [(hm Y hY Δ hΔ).1, hα']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
