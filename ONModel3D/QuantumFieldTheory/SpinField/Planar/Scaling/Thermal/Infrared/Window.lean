module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Response

/-! The input to the thermal mass contradiction on one realization.
Every condition is stated before choosing the dyadic energy function.
The two gaps supplied by the fixed and moving tests can differ. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Critical Critical.Interaction Filter Infrared

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
  {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}
  {G : ℝ → ℝ} {H A : Dipole} {α γ η : ℝ} {E : FieldLaw 2 → ℝ}

/-- Use free-box comparisons and finite magnetic records on the
actual heated row. The energy upper bound, both wall recursions and
the disappearance of the zero vector are derived before iteration. -/
theorem HeatedLimit.spectral_of_windows (h : HeatedLimit ν S p T q u Q P)
    (hS : IsRawField S) (hT : Tendsto T atTop atTop) (hq : 0 < q)
    (hB : Current.BoundedTwist) (ho : Reheat.Orbit P G η)
    (hs : ∀ Y ∈ Infrared.cluster P G, ∃ Δ : ℝ, Scales Y Δ)
    (hH : H.Admissible) (hi : H.Inside)
    (hc : ∀ Y ∈ Infrared.cluster P G, ∀ Δ : ℝ, Scales Y Δ → Channel Y Δ (E Y))
    (hα : 0 < α) (hR : Spectrum P G E H A α)
    (ht : ComparisonAtScale (h.lattice hS) P G E H)
    (hγ : 0 < γ) (hr : Reconstruction (h.lattice hS) P G E H A γ) :
    Reheat.Spectral (h.lattice hS) P G H A := by
  let δ := min α (min γ (1 / 4000))
  have hd : 0 < δ := lt_min hα (lt_min hγ (by norm_num))
  have he : δ ≤ 1 / 4000 := (min_le_right _ _).trans (min_le_right _ _)
  have hg : δ ≤ γ := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨C, hC, htest⟩ := h.boundedTests hS hT hq hB G hi
  refine h.spectral hS hT hq ho hs hH hi hd he (hR.mono (min_le_left _ _)) hc ht
    fun d h' => (hr.mono hg).recovery htest hC ?_ h'
  intro Y hY Δ hΔ
  have hm := (lt_min_iff.mp (h.margin hS hT hq.le ho hY hΔ (hc _ hY Δ hΔ))).1
  linarith only [he, hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
