module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Evolution.Motion

/-! Both the induced push and its adjoint are contractions on the entire
physical Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution

open Critical Filter Set Metric
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion Translation conjugate)
open Rigid.Special.Axis.Dilation (Speed)
open Thermal.Dose.Transport.Physical (scaling)
open Real (log)
open scoped Topology InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {R : Spacing} {r t : ℝ}
    {x y : H}
local notation "B" => planeNet G.net (ball 0 1)
variable (u : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (v : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
    (b : Speed G T)
local notation "U₀" => unitary (standard u v)

open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)

theorem bounded {V : Motion H} (hv : V G.vacuum = G.vacuum)
    (hi : conjugate V B ≤ B) (x : H) : ‖Carry.push u v u v hv hi x‖ ≤ ‖x‖ := by
  let i := cyclic_conjugate u hv rfl
  let k := cyclic_conjugate v hv
    (UniqueCFT.Geometry.Wedge.conjugate_commutant ..).symm
  let L := Nest.restrict hi i k u v
  have he : ‖L‖ ≤ 1 :=
    L.opNorm_le_bound zero_le_one fun y => (Nest.contract hi i k u v y).trans_eq (one_mul _).symm
  change ‖L.adjoint (V x)‖ ≤ _
  refine (L.adjoint.le_opNorm _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map,V.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) he

theorem bound (h : Supports u v b R r) (x : H) (t : ℝ) : ‖row u v b h x t‖ ≤ ‖x‖ :=
  bounded u v _ _ x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution
end
