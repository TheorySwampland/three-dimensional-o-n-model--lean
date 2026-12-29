module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Clock.Bound

/-! Unconditioned occupation of the sampling belt at its own temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (twoPoint)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Relative (clock)
open Equator.Window.Bridge.Mesh (unit)
open Equator.Window.Ramp (Gap ball)
open Equator.Window.Ramp.Budget.Geometry (belt)

variable {c : Site} {R : ℕ} {D : Finset Site}

def Transit (β : Length.Band) (g : Gap c R D)
    (Λ : Finset Site) (N η : ℝ) (k : ℕ) : Prop :=
  ∀ a b : ↥Λ, a.val ∈ ball c R g.low → b.val ∉ ball c R g.high →
    b.val ∈ move c (box (2*R)) →
    ∃ f : Site → ↥Λ, (∀ z ∈ belt g, (f z).val = z) ∧
      (NonGaussian.Bridge.Occupation.law (freeGraph (Length.in_band β.property).1.le Λ) a b).real
        {h | (clock f).spent (belt g) h < unit (XY.freeState β) R/N^η} ≤
        (1/N^k * twoPoint (XY.freeState β) (b.val-a.val))/3

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge
end
