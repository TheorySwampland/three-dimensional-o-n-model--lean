module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average.Separation
import Mathlib.Tactic.Ring

/-! Return all powers before applying the ordinary and magnetic regrouping identities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


open Vacuum (pieces distant)
open Translation.Packet (Reading labels packets mem_packets total value)
open Stress.Fixed.Construction.Mesh.Root
open Shield.Frontier.Letter (Mesh Register)
open Precision.Count (Connected)
open scoped Classical Topology
open Real (exp)
open Filter Metric

variable {m j n N ℓ k p : ℕ} {H r u δ s B c v : ℝ} {t : ℂ}
    {U U' : ℕ → Finset Site} {M X W : Finset Site}
    {D S P V : Finset (Finset Site)} {z b : Reading}
    {q q' : ℂ → Reading} {w : ℕ → Finset Site → ℂ}
    {R : Register Site}

open Turn
open Turn.Draw (Marked)
variable {T : Finset (Finset Site)} {v₀ : Marked}

theorem restore_lift (ht : Acceleration.Register.Packet H T) :
    Packet.restore t (lift m H S t b) T =
      ∑ c : Draw.Choice m H S T, Draw.cost c • Packet.restore t b (Draw.assemble c) := by
  rw [Packet.restore,lift,mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [Packet.restore,Complex.real_smul,show t^size (Draw.assemble c) =
    t^size T * t^(size (Draw.assemble c)-size T) by
      rw [← pow_add,Nat.add_sub_of_le (choice_size ht c)]]
  ring

theorem restore_pass (g : Geometry m H r u δ)
    (hv : Acceleration.Register.Packet H v₀.1)
    (ht : T ∈ packets H (distant (lattice H) P (M ∪ Draw.output m v₀.2))) :
    t^size v₀.1 * Packet.restore t (pass m H S t b v₀) T =
      ∑ c : Draw.Choice m H S T, Draw.cost c •
        Packet.restore t b (v₀.1 ∪ Draw.assemble c) := by
  rw [Packet.restore,pass,← mul_assoc,← pow_add,mul_sum]
  refine sum_congr rfl fun c _ => ?_
  have he := choice_degree g hv ht c
  rw [Packet.restore,Complex.real_smul,show t^size (v₀.1 ∪ Draw.assemble c) =
    t^(size v₀.1 + size T)*t^(size (v₀.1 ∪ Draw.assemble c) - (size v₀.1+size T)) by
      rw [← pow_add,Nat.add_sub_of_le he]]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average
end
