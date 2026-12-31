module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Inverse
import Mathlib.Data.Fintype.BigOperators

/-! A change of summation for a joint reading, including dependent inputs indexed by the original support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

variable {E : Type*} [AddCommMonoid E]

theorem regroup (g : Geometry m H r u δ) (hp : Includes m H S P)
    (f : ∀ D, D ⊆ S → E) :
    (∑ D : ↥(packets H S), f D.val (mem_packets.mp D.property).1) =
      ∑ T ∈ (blocks (lattice H)).families P, ∑ c : Choice m H S T,
        f (assemble c) (within c) := by
  let e := Equiv.ofBijective _ (bijective g hp)
  refine Eq.trans (Fintype.sum_equiv e.symm _ (fun p => f (assemble p.2) (within p.2)) ?_) ?_
  · intro D
    obtain ⟨p,rfl⟩ := e.surjective D
    rw [e.symm_apply_apply]
    rfl
  rw [Fintype.sum_sigma]
  exact sum_attach _ (fun T => ∑ c : Choice m H S T, f (assemble c) (within c))

theorem regroup_sum (g : Geometry m H r u δ) (hp : Includes m H S P)
    (f : Finset (Finset Site) → E) :
    (∑ D ∈ packets H S, f D) =
      ∑ T ∈ (blocks (lattice H)).families P, ∑ c : Choice m H S T, f (assemble c) :=
  (sum_attach _ f).symm.trans (regroup g hp (fun D _ => f D))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
