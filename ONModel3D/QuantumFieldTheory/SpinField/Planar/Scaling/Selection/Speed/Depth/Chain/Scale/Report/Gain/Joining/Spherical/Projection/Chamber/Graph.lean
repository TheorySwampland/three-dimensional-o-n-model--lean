module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Projection

/-! The signed graph coordinates are closed. Their inclusion has
norm exactly one on each vector, also on the zero-dimensional subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open Network Network.Flow
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open Projection.Carrier (State)
open scoped Classical

variable {E G W U V J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
    {ε : ℝ}

open Polarity (neg)

def sheet (ε : ℝ) := (neg - ε • (1 : N Graph →L[ℝ] N Graph)).ker

instance complete (ε : ℝ) : CompleteSpace ↥(sheet ε) :=
  IsClosed.completeSpace_coe (hs := (neg - ε • (1 : N Graph →L[ℝ] N Graph)).isClosed_ker)

theorem mem (x : N Graph) : x ∈ sheet ε ↔ neg x = ε • x := sub_eq_zero

theorem sign (h : ε^2 = 1) (x : N Graph) : neg (shadow neg ε x) = ε • shadow neg ε x := by
  rw [shadow_apply,map_smul,map_add,map_smul,Coupling.neg_twice,smul_comm ε (2:ℝ)⁻¹,
    smul_add ε,smul_smul ε ε,← sq,h,one_smul,add_comm]

def axis (h : ε^2 = 1) : Projection.Section (N Graph) (sheet ε) where
  push := (sheet ε).subtypeL
  pull := (shadow neg ε).codRestrict (sheet ε) fun x => (mem _).mpr (sign h x)
  identity x := by
    apply Subtype.ext
    change shadow neg ε x.val = x.val
    rw [shadow_apply,(mem _).mp x.property,smul_smul,← sq,h,one_smul,
      ← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem signed (h : ε^2 = 1) : Signed (axis h) neg ε :=
  ⟨fun _ => rfl,fun x => (mem _).mp x.property,fun _ => rfl⟩

theorem contract (h : ε^2 = 1) (x : N Graph) : ‖(axis h).pull x‖ ≤ ‖x‖ :=
  (signed h).contract Coupling.neg_cost h x

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
