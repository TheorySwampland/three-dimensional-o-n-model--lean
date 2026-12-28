module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Table

/-! # Wider probe channels alongside the ordinary magnetic net -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Critical.Interaction hiding radius
open StatisticalMechanics.PhaseDiagram (SpinGroup)
open Grid (Law turn)
open scoped Topology

open Grid (Window)
open Real

namespace Sensor

variable (S : Sensor)

structure Wide (R N : ℝ) : Prop where
  lower : R ≤ 2 * S.length
  upper : S.length ≤ 64 * R
  height : S.height ≤ 2
  center : ‖S.center‖ ≤ R * (Real.exp N / 10)

variable {S} (W : Window) {ν : Law} {k R N : ℝ}

theorem Wide.length_ge (hs : S.Wide R N) (hR : 8 ≤ R) : 4 ≤ S.length :=
  by linarith only [hR, hs.lower]

theorem Wide.bound (hs : S.Wide R N) (h : Control ν R N) (hR : 8 ≤ R)
    (hk : 4 ≤ k) (hc : cost W k ≤ exp N) : WindowBound N (S.profile W ν R k) := by
  have he : 100 ≤ exp N := by linarith [h.large, add_one_le_exp N]
  exact S.bound W h.free h.pos (hs.length_ge hR) hs.lower hs.height hk hc
    (by nlinarith [hs.center, hs.upper])

theorem Wide.moved (hs : S.Wide R N) (h : Control ν R N) (hR : 8 ≤ R)
    (hk : 4 ≤ k) (hc : cost W k ≤ exp N) (g : SpinGroup 3)
    {v : Point 2} (hv : ‖v‖ ≤ 1) :
    WindowBound N ((S.move g v).profile W ν R k) := by
  have he : 100 ≤ exp N := by linarith [h.large, add_one_le_exp N]
  refine (S.move g v).bound W h.free h.pos (hs.length_ge hR) hs.lower hs.height hk hc ?_
  change ‖turn g S.center + v‖ + S.length ≤ _
  nlinarith [hs.center, hs.upper, Grid.turn_le g S.center, norm_add_le (turn g S.center) v]

end Sensor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
