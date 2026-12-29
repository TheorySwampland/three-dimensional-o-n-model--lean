module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Bounds

/-! Local mark estimates with both bridges taken at the temperature
of the same row. The one-mark cost retains the ordinary free pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Local

open NonGaussian Bridge StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (axial)
open NonGaussian.Qualification (amplitude)
open Current.Twist.Row.Aperture.Saving
open scoped ENNReal

variable {N : ℕ} (τ : Length.Band)
local notation "ν" => XY.freeState τ
local notation "G" N => Clock.graph τ N

structure Charges (x y : Cell N) (L t S : ℝ) (r j : ℕ) (C : ℝ) : Prop where
  single : ∀ a ∈ band (N := N) x.val t S, ∀ u v : Cell N,
    2*S ≤ dist u.val x.val → 2*S ≤ dist v.val x.val →
      forward (G N) (ball x.val L) x y (a,a) (u,v) ≤
        ENNReal.ofReal (C * amplitude ν (2^j)^3 * (axial ν r + twoPoint ν (u.val-v.val)))
  paired : ∀ a ∈ band (N := N) x.val t S, ∀ c ∈ band (N := N) x.val t S,
    t ≤ dist a.val c.val → forward (G N) (ball x.val L) x y (a,a) (c,c) ≤
      ENNReal.ofReal (C * amplitude ν (2^j)^4)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Local
end
