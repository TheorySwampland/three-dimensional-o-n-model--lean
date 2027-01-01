module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Fair.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Factors
import Mathlib.Tactic.Ring
/-! A physical transfer pays the ordinary degree on every child before averaging over its possible position marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair

open Finset
open scoped Classical

open Translation.Reversal (divide recover recurrence Regular marginal convolution pressure diagonal)

variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup G] [Module ℂ G]
    {t : ℂ} {a : Finset Site → ℂ}
    {X Y A B : Finset Site}

open Acceleration.Register (support lattice size mem_support apart_iff)
open Translation.Reversal (gas split_packet split_support support_split table normalizedPacket)
open Translation.Packet (Reading)

variable {D V P : Finset (Finset Site)} {H : ℝ}

open Acceleration.Register (Geometry)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Translation.Packet (packets mem_packets labels remaining seedRegister outside)
open Translation.Vacuum (pieces distant)

variable {m : ℕ} {r u δ : ℝ} {Z M W : Finset Site} {T S : Finset (Finset Site)}

open Turn.Draw (Marked Mark Choice assemble output title_singleton mem_output)
variable {v : Marked} {z b : Reading}

open Translation.Packet (restore)
open Translation.Reversal.Average (lift choice_size)
open Turn.Draw (cost)
open Translation.Vacuum (blocks)

theorem packet (g : Geometry m H r u δ) (ht : Acceleration.Register.Packet H T)
    (c : Choice m H S T) : Acceleration.Register.Packet H (assemble c) := by
  have hh : T ∈ packets H T := mem_packets.mpr ⟨Subset.rfl,ht⟩
  rw [Translation.Packet.packets_eq (fun X hx => ht.connected X hx)] at hh
  exact (Turn.Draw.components c ((blocks _).mem_families.mp hh).2).packet g

def physical (m : ℕ) (H : ℝ) (S : Finset (Finset Site)) (p : Reading)
    (k : Finset Site → ℂ) : Reading :=
  fun T => ∑ c : Choice m H S T, (Turn.Draw.cost c : ℂ) *
    divide 1 (gas H p) k (support (assemble c))

theorem restore_lift (g : Geometry m H r u δ) (ht : Acceleration.Register.Packet H T)
    (α : ℂ) {k : Finset Site → ℂ}
    (he : ∀ c : Choice m H S T, ∀ Y ⊆ support (assemble c),
      k Y = α * t^Y.card * table H b Y) :
    physical m H S (restore t z) k T =
      α * t^size T * lift m H S t (normalizedPacket t H (gas H z) b) T := by
  rw [physical,lift,mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [divide_restore g.positive.le _ _ _ α (he c),(packet g ht c).support_card,
    normalizedPacket]
  have hs := choice_size ht c
  rw [show t^size (assemble c) = t^size T * t^(size (assemble c)-size T) by
    rw [← pow_add,Nat.add_sub_of_le hs]]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair
end
