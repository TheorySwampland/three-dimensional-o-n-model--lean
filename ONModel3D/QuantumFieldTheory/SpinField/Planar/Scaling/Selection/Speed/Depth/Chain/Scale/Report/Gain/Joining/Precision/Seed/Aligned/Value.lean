module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Aligned.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Aligned.Isometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Price

/-! Translate the full marked value without changing the expansion variable
or discarding any Taylor order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow Acceleration
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space slide displace measurable_slide)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y : Finset Site} {z : Site}
    {η θ : Wide} {n k l m : ℕ}

open Acceleration.Start (Source)

namespace Bare.Covariant

variable {e : Register.shift z X = Y} {D : Bare F u r X η θ B} {E : Bare F u r Y η θ B}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : Inputs V (N (Mark F u r X))} {Q : Inputs V (N (Mark F u r Y))}
    (h : Covariant e D E) (S : Source F u r θ V) {v : V}
    (hv : ∀ l m, Q l m (fun _ => v) = transmit e (P l m (fun _ => v)))

include h hv

theorem value_slide (t : ℝ) :
    value (E.recipe S) Q (t,v) = displace e (value (D.recipe S) P (t,v)) := by
  rw [value,value,displace_tsum]
  exact tsum_congr (h.coeff_slide S hv t)

end Bare.Covariant

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
