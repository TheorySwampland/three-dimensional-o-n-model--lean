module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Sweep

/-! For a long pair the two contacts are opposite ends of
a diameter. The spherical radius is half the sum of the two angular
radii along this diameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Metric Real Set
open Latitude (widths)

def radialSize (θ : ℝ) (g : Chart) (r : ℝ) :=
  arctan (Level.orbit (θ,r) * (g.radius r + ‖g.center r‖) / 2) +
  arctan (Level.orbit (θ,r) * (g.radius r - ‖g.center r‖) / 2)

structure Wide (θ : ℝ) (g : Chart) : Prop where
  diameter : ∀ r ∈ widths, dist (g.start r) (g.finish r) = 2*g.radius r
  lower : ∀ r ∈ widths, ∀ s ∈ widths, r < s →
    (s-r)/10000 ≤ radialSize θ g s - radialSize θ g r
  upper : Steady 1000 (radialSize θ g)
  small : ∀ r ∈ widths, ‖g.center r‖ ≤ 1/100
  size : ∀ r ∈ widths, g.radius r ∈ Icc (2/25) (1/2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
