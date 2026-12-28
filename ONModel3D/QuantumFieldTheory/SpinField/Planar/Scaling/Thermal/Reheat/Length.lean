module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Restrict
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Geometry

/-! The ordinary part of the correlation-length estimate in
`reheat/length.md`. The comparison at either endpoint uses only the
history in the same temperature row up to that endpoint. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}
variable {η c C β : ℝ} {L : ℕ}

theorem eventually_band (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hu : Tendsto u atTop atTop) :
    ∀ᶠ i in atTop, temperature betaChi T (u i) q ∈ Set.Icc (betaChi / 2) betaChi := by
  filter_upwards [Ring.eventually_band (u := u) NonGaussian.Threshold.betaChi_pos
    (hT.comp hu) q] with i hi
  have h := hi q ⟨hq, le_rfl⟩
  exact ⟨h.1, h.2.2⟩

/-- Only the starting row may depend on the fixed physical range. -/
theorem eventually_short (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hu : Tendsto u atTop atTop)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0)) (A : ℝ) :
    ∀ᶠ i in atTop, ∀ L : ℕ, (L : ℝ) ≤ A * u i →
      (L : ℝ) * m (temperature betaChi T (u i) q) ≤ 1 := by
  have ht := hz.const_mul A
  rw [mul_zero] at ht
  filter_upwards [eventually_band hT hq hu, ht.eventually_le_const zero_lt_one] with i hi h L hL
  exact (mul_le_mul_of_nonneg_right hL (m_nonneg (Length.in_band hi))).trans
    ((mul_assoc _ _ _).trans_le h)

theorem Growth.history (hg : Growth η c C) (hc : 0 < c)
    (hβ : β ∈ Set.Icc (betaChi / 2) betaChi) (hL : (L : ℝ) * m β ≤ 1) :
    Charge.Regular (boxSum (XY.freeState β)) (3 / 2 + η) c⁻¹ L := by
  intro l hl hlL
  have h₁ : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have h₂ : 0 < (L : ℝ) := Nat.cast_pos.mpr (hl.trans hlL)
  rw [show (l : ℝ) / L = ((L : ℝ) / l)⁻¹ by rw [inv_div],
    Real.inv_rpow (by positivity), ← mul_inv, le_inv_mul_iff₀ (by positivity)]
  exact (hg β hβ l L hl hlL hL).1

/-- Axial values and box densities in one row are comparable inside
the mass cutoff, with an absolute starting radius. -/
theorem Growth.density (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) :
    ∃ (n : ℕ) (d : ℝ), 1 ≤ n ∧ 0 < d ∧
      ∀ β ∈ Set.Icc (betaChi / 2) betaChi, ∀ L : ℕ, n ≤ L → (L : ℝ) * m β ≤ 1 →
        d * NonGaussian.Threshold.boxDensity (XY.freeState β) L ≤ axial (XY.freeState β) L := by
  obtain ⟨n, d, hn, hd, hl⟩ := Record.Axis.restricted_lower
    (show (1 : ℝ) ≤ 3 / 2 + η by linarith) (inv_pos.mpr hc)
  exact ⟨n, d, hn, hd, fun _ hβ _ hi hL =>
    hl (free_regular (Length.in_band hβ)) hi (hg.history hc hβ hL)⟩

/-- Both axial powers with constants chosen before the temperature. -/
theorem Growth.axial_bounds (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) :
    ∃ (n : ℕ) (d D : ℝ), 1 ≤ n ∧ 0 < d ∧ 0 < D ∧
      ∀ β ∈ Set.Icc (betaChi / 2) betaChi, ∀ l L : ℕ,
        n ≤ l → l ≤ L → (L : ℝ) * m β ≤ 1 →
        d * ((L : ℝ) / l) ^ (1 + η) * axial (XY.freeState β) L ≤ axial (XY.freeState β) l ∧
        axial (XY.freeState β) l ≤ D * ((L : ℝ) / l) ^ (3 / 2 - η) * axial (XY.freeState β) L := by
  obtain ⟨n, d, D, hn, hd, hD, hl⟩ := Record.Axis.restricted (2 - η)
    (show (1 : ℝ) ≤ 3 / 2 + η by linarith) (inv_pos.mpr hc) hC
  refine ⟨n, d, D, hn, hd, hD, ?_⟩
  intro β hβ l L hnl hlL hL
  have hb := Length.in_band hβ
  have hlm := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlL) (m_nonneg hb)).trans hL
  have hr := free_regular hb
  have hratio := (div_le_iff₀ (Record.Axis.regular_positive hr l)).mpr
    (hg β hβ l L (hn.trans hnl) hlL hL).2
  have h := hl hr hnl hlL (hg.history hc hβ hL) (hg.history hc hβ hlm) hratio
  rw [show (3 : ℝ) - (2 - η) = 1 + η by ring, show (3 : ℝ) - (3 / 2 + η) = 3 / 2 - η by ring] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
