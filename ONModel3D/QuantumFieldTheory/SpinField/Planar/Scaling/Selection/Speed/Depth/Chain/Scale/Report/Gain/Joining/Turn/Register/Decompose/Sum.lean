module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Join
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Module

/-! Sum over the independent markings exactly once before projecting to the unmarked fine observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset Reference
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open Acceleration.Register (Packet support size span region Geometry lattice mem_support subset_support)
open Translation.Vacuum (blocks touch)
open scoped Classical

variable {X Y Z M : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E S T P V W : Finset (Finset Site)} {p q a b : Marked} {C C' : Finset Marked}


open Translation.Packet (packets mem_packets)

variable {G : Type*} [AddCommMonoid G] [Module ℝ G]

theorem total (H : ℝ) (S : Finset (Finset Site)) (f : Finset (Finset Site) → G) :
    (∑ p ∈ markedPackets H S, price p.1 • f p.1) = ∑ D ∈ packets H S, f D := by
  rw [markedPackets,sum_sigma]
  refine sum_congr rfl fun D hD => ?_
  change (∑ _ : Mark D, price D • f D) = _
  rw [← sum_smul,price_total (mem_packets.mp hD).2,one_smul]

theorem regroup (g : Geometry m H r u δ) (hp : Includes m H S P)
    (f : Marked → G) :
    (∑ p ∈ markedPackets H S, price p.1 • f p) =
      ∑ T ∈ (blocks (lattice H)).families P, ∑ c : Choice m H S T,
        cost c • f (combined (ensemble c)) := by
  have he : (∑ v : Rows m H S P, cost v.2 • f (combined (ensemble v.2))) =
      ∑ p : ↥(markedPackets H S), price p.val.1 • f p.val := by
    refine Fintype.sum_equiv (Equiv.ofBijective _ (bijective g hp)) _ _ fun v => ?_
    exact congrArg (· • f (combined (ensemble v.2)))
      (cost_eq v.2 g ((blocks _).mem_families.mp v.1.property).2)
  rw [Fintype.sum_sigma] at he
  rw [← sum_attach (markedPackets H S) (fun p => price p.1 • f p),
    ← sum_attach ((blocks (lattice H)).families P)
      (fun T => ∑ c : Choice m H S T, cost c • f (combined (ensemble c)))]
  exact he.symm

theorem regroup_sum (g : Geometry m H r u δ) (hp : Includes m H S P)
    (f : Finset (Finset Site) → G) :
    (∑ D ∈ packets H S, f D) =
      ∑ T ∈ (blocks (lattice H)).families P, ∑ c : Choice m H S T, cost c • f (assemble c) :=
  (total _ _ f).symm.trans (regroup g hp (fun p => f p.1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
