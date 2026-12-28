module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Stop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Enlarge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Deficit

/-! One lower constant for the axial dipole and the fourth-moment deficit on every integer radius of a mass window. The two endpoint tests are only used at large dyadic maxima of susceptibility divided by radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)

variable {K M : ℝ} {L : ℕ}

theorem PeakTests.window (h : PeakTests K M L) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (ht : Current.BoundedTwist) (D : ℝ) :
    ∃ c > (0:ℝ), ∀ β : Band, ∀ s : ℕ, 64 ≤ s → (s:ℝ) * m β ≤ D →
      c * level β s ^ 2 ≤ axial (XY.freeState β) s ∧
      c ≤ NonGaussian.Charge.gap (XY.freeState β) s := by
  obtain ⟨hw⟩ := h.input hK hM ht
  obtain ⟨d,hd,ha⟩ := hw.density D
  obtain ⟨ε,hε,hg⟩ := gap_of_axial ht hd
  refine ⟨min d ε,lt_min hd hε,fun β s hs hm => ?_⟩
  have he := ha β β.property s (by omega) hm
  refine ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans ?_,
    (min_le_right ..).trans (hg β s hs he)⟩
  rw [level_sq (in_band β.property)]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
