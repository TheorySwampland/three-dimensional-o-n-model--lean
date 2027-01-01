module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Active

/-! Convergence of the corrected finite rule in each row suffices for the complete mixed sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Cluster (Scheme)
open Acceleration.Register (Geometry Packet size)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic (N)
open scoped Classical

open Filter
open UniqueCFT.Report (Law)
open scoped Topology
variable {ι A I J : Type} {f : Filter ι} [Fintype A] [Fintype I] [Fintype J]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Finset I)
    {L : J → I → Law A} {L' : ι → J → I → Law A} (R : J → I → Law A)
    {d : J → E} {d' : ι → J → E}

theorem apply_limit (h : ∀ z i a, Tendsto (fun j => (L' j z i).mass a) f (𝓝 ((L z i).mass a)))
    (hd : ∀ z, Tendsto (fun j => d' j z) f (𝓝 (d z))) :
    Tendsto (fun j => Raise.applyRows M (L' j) R (d' j)) f (𝓝 (Raise.applyRows M L R d)) := by
  refine tendsto_pi_nhds.mpr fun y => tendsto_finsetSum _ fun z _ => ?_
  refine Tendsto.smul ?_ (hd z)
  unfold Raise.kernel
  refine tendsto_finsetProd _ fun i _ => ?_
  by_cases he : i ∈ M
  · simp only [ite_eq_left he]
    exact (h z i (y i)).sub tendsto_const_nhds
  simp only [ite_eq_right he]
  exact h z i (y i)

theorem restore_limit (p : Law J) {x : E} {x' : ι → E}
    (hd : Tendsto d' f (𝓝 d)) (hx : Tendsto x' f (𝓝 x)) :
    Tendsto (fun j => Lift.restoreSum p (d' j) (x' j)) f (𝓝 (Lift.restoreSum p d x)) := by
  have he : Tendsto (fun i => ∑ j, d' i j) f (𝓝 (∑ j, d j)) :=
    tendsto_finsetSum _ fun j _ => tendsto_pi_nhds.mp hd j
  exact tendsto_pi_nhds.mpr fun j =>
    ((tendsto_pi_nhds.mp hd j).sub (tendsto_const_nhds.smul he)).add
      (tendsto_const_nhds.smul hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
