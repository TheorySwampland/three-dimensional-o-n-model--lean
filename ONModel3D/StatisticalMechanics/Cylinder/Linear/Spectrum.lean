module

public import ONModel3D.StatisticalMechanics.Cylinder.Linear.Plane
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Spectrum
import Mathlib.Tactic

/-! Comparison of the centered spin spectrum to the susceptibility
in any coordinate, at every frequency and homogeneous real field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Linear

open MeasureTheory
open FixedCenter.Large.Spectrum (wind)
open Concentration (timeAxis firstAxis secondAxis)
open Shape (Box Frequency residue magnetic volume_pos fourier_eq phase_zero)

variable {N L : ℕ+} {β ρ m t : ℝ} {r : ℕ} [NeZero r]

/-- At the longitudinal axis the centering must be retained while removing
all three frequencies, including the last nonzero one. -/
theorem spectrum_le_zero (hL : Even L.val) (hβ : 0 ≤ β) (i : Fin N) (k : Frequency) :
    Shape.spectrum N L β ρ m r t i k ≤ Shape.spectrum N L β ρ m r t i 0 := by
  let u (s : Spin N) := s.val i - if i = 0 then magnetic N L β ρ m r t else 0
  have hu : Continuous u :=
    ((EuclideanSpace.proj i).continuous.comp continuous_subtypeVal).sub continuous_const
  let q := residue L r k
  let g₁ (x : Box L r) := wind q.2.1 x.2.1 * wind q.2.2 x.2.2
  let g₂ (x : Box L r) := wind q.2.2 x.2.2
  have h₀ := remove_axis (timeAxis (r * L.val) L) (hL.mul_left r) hβ 0 (Shape.field L ρ m t)
    hu (g := g₁) (by
      intro x a
      change wind q.2.1 (x.2.1 - 0) * wind q.2.2 (x.2.2 - 0) = _
      rw [sub_zero, sub_zero]) q.1
  have h₁ := remove_axis (firstAxis (r * L.val) L) hL hβ 0 (Shape.field L ρ m t)
    hu (g := g₂) (by
      intro x a
      change wind q.2.2 (x.2.2 - 0) = _
      rw [sub_zero]) q.2.1
  have h₂ := remove_axis (secondAxis (r * L.val) L) hL hβ 0 (Shape.field L ρ m t)
    hu (g := fun _ => 1) (fun _ _ => rfl) q.2.2
  simp only [mul_one] at h₂
  unfold Shape.spectrum
  refine div_le_div_of_nonneg_right ?_ (volume_pos L (NeZero.pos r)).le
  simp only [fourier_eq, phase_zero, mul_one]
  exact h₀.trans (h₁.trans h₂)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Linear
end
