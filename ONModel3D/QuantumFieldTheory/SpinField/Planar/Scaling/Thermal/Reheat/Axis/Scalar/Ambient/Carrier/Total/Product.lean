module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Ordered.Read
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Ordered.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Ordered.Power
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Ordered.Power
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Ordered.Product

/-! Every finite product of sharp-time magnetic readings has a finite eighth moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Total

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Critical.Rotation (Plane)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Probe (Letter Traces)
open Selection.Letter.Packet.Field.Annulus (move)
open Recovery.Plane (future)
open scoped Topology ENNReal InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {M : MomentFamily 2}
    (hS : IsRawField S) (hQ : Q ∈ family S) {hm : RepresentsMoments Q M}

open Equator.Rigid.Special.Axis.MagneticNet (product_memLp_of_square memLp_eight_of_square_square)

include hS hQ

theorem product_memLp (T : Traces hm) {k : ℕ} (b : Fin k → Letter) (s : Fin k → ℝ) :
    MemLp (fun w => ∏ i, T.read (b i).color (b i).level (b i).point.2
      (move (Pi.single 0 (s i)) w)) 2 Q.toMeasure := by
  let l (i : Fin k) := (b i).color
  obtain ⟨R,hR⟩ := Surface.Lift.placed_square_bound hS hQ hm l s
    (fun i => (b i).plane_smooth) (fun i => (b i).plane_compact) (fun i => (b i).plane_nonneg)
    (Y := fun i => T.vector 0 (b i).level (b i).point.2) (fun i => T.reference _ _)
  exact product_memLp_of_square (fun n i => (continuous_eval_const _).aestronglyMeasurable)
    (fun i => Surface.Lift.placed_inMeasure hS hQ hm (l i) (s i)
      (T.limit (b i).color (b i).level (b i).point.2)
      (T.real (b i).color (b i).level (b i).point.2)) hR

theorem product_memLp_eight (T : Traces hm) {k : ℕ} (b : Fin k → Letter) (s : Fin k → ℝ) :
    MemLp (fun w => ∏ i, T.read (b i).color (b i).level (b i).point.2
      (move (Pi.single 0 (s i)) w)) 8 Q.toMeasure := by
  let b₂ := Fin.append b b
  let s₂ := Fin.append s s
  apply memLp_eight_of_square_square (product_memLp hS hQ T b s)
  simpa only [b₂, s₂, Fin.prod_univ_add, Fin.append_left, Fin.append_right, ← pow_two] using
    product_memLp hS hQ T (Fin.append b₂ b₂) (Fin.append s₂ s₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Total
end
