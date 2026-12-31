module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Layer

/-! The local action commutes with every lattice shift, before forgetting
positions or summing over letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Support (Fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b : ℝ} {X : Finset Site}

open Network.Volume (Space)
open Support (slide)
open Letter.Period.Magnetic.Placement renaming translate → moveGraph
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {Y : Finset Site} {z : Site}

namespace Placement

variable (p : Placement F u r U T b) (e : Register.shift z X = Y)

variable (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r X))
  (g : Table.Map (Site × Fiber F u r Y))
  (h : ∀ x q, g (z+x,slide e q) = f (x,q))

include h in
theorem layer_congr {M : ℝ} (d : Coefficients F M) (a : Wide) (j : ℕ) :
    N.eval _ ((p.layer d Y a j).run (slide e w)) g =
      N.eval _ ((p.layer d X a j).run w) f := by
  rw [p.layer_eval,p.layer_eval,p.vacuum_integral e w f g h]
  refine congrArg (· - _) (Finset.sum_congr rfl fun i _ => ?_)
  exact congrArg (d.arm j i * ·) (tsum_congr fun n => p.arm_integral e w f g h i a n)

end Placement

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
