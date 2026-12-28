module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Wire
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Length
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Shell

/-! Inside the mass window, replace the two magnetic levels by axial
readings of the same row. The outer reading may be rounded inward. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm

open StatisticalMechanics.PhaseDiagram
open Critical (pointDecayConstant pointDecayConstant_pos)
open Critical.Drop (axial)
open NonGaussian (betaChi)
open Length (in_band)
open Length.Weak (level_pos level_sq)

variable {β η c C : ℝ} {l b u : ℕ}

private theorem ratio (hb : β ∈ Set.Icc (betaChi / 2) betaChi)
    (hl : 1 ≤ l) (hbu : b ≤ u) (hc : 0 < c)
    (hu : c * NonGaussian.Threshold.boxDensity (XY.freeState β) u ≤ axial (XY.freeState β) u) :
    (Length.Weak.level β u / Length.Weak.level β l)^2 ≤
      (pointDecayConstant / c) * (axial (XY.freeState β) b / axial (XY.freeState β) l) := by
  have hβ := in_band hb
  have hp := pointDecayConstant_pos
  have ha := free_axial_pos hβ.1 l
  have ht := level_pos hβ hl
  have h₁ : axial (XY.freeState β) l ≤ pointDecayConstant * Length.Weak.level β l ^ 2 := by
    rw [level_sq hβ]
    exact Record.Axis.regular_upper (free_regular hβ) hl
  have h₂ : c * Length.Weak.level β u ^ 2 ≤ axial (XY.freeState β) b := by
    rw [level_sq hβ]
    exact hu.trans ((free_regular hβ).axial_antitone hbu)
  rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_le_mul h₂ h₁ ha.le (free_axial_pos hβ.1 b).le
  linarith only [h]

/-- Only the outer comparison radius needs the mass cutoff. -/
def AxialBound (M : ℝ) (d : ℕ) : Prop :=
  ∀ β ∈ Set.Icc (betaChi / 2) betaChi, ∀ t r L l R b : ℕ, 4*t ≤ r → d ≤ r →
    4*(r+1) ≤ l → l ≤ R → 128*R ≤ L → b ≤ 64*R → (L : ℝ) * m β ≤ 1 →
    Rewire.failure β t r L ≤ M * (axial (XY.freeState β) b / axial (XY.freeState β) l)^2

theorem axial_bound (ht : Current.BoundedTwist) (hg : Reheat.Growth η c C)
    (hη : 0 < η) (hc : 0 < c) :
    ∃ M > (0:ℝ), ∃ d : ℕ, AxialBound M d := by
  obtain ⟨A,hA,d,hf⟩ := magnetic_bound ht
  obtain ⟨n,D,_,hD,hd⟩ := hg.density hη hc
  have hp := pointDecayConstant_pos
  refine ⟨A * (pointDecayConstant / D)^2, by positivity, max d n, ?_⟩
  intro β hb t r L l R b hr hr' hl hR hm hu hcut
  have hβ := in_band hb
  have he : ((64*R:ℕ) : ℝ) * m β ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : 64*R ≤ L)) (m_nonneg hβ)).trans hcut
  have h := ratio hb (by omega : 1 ≤ l) hu hD (hd β hb _ (by omega) he)
  refine (hf β hb t r L l R hr (by omega) hl hR hm).trans ?_
  rw [show 4 = 2*2 by decide, pow_mul, mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h 2) hA.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm
end
