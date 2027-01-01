module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Reach

/-! The actual child value is a bilinear reading of one normalized frozen packet and the ordinary collapsed exterior. This identity also holds at the empty terminal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final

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

open Acceleration.Register (Geometry output title_singleton mem_output)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Translation.Packet (packets mem_packets labels remaining seedRegister outside)
open Translation.Vacuum (pieces distant)

variable {m : ℕ} {r u δ : ℝ} {Z M W : Finset Site} {T S : Finset (Finset Site)}

open Translation.Reversal (child)
open Translation.Packet (Choice assemble within assembled assemble_output disjoint_choice)

variable {l : Finset Site → E} {o : Finset Site → F} {z b : Reading}
    (J : E →ₗ[ℂ] F →ₗ[ℂ] ℂ)

def raised (m : ℕ) (H : ℝ) (Z : Finset Site) (t : ℂ) (z : Reading)
    (o : Finset Site → F) (T : Finset (Finset Site)) : F :=
  ∑ c : Choice m H (pieces (lattice H) Z) T, t^(size (assemble c)-size T) •
    divide t (gas H z) o (support (assemble c))

theorem pass (g : Geometry m H r u δ)
    (hv : V ∈ packets H (pieces (lattice H) Z))
    (ht : T ∈ packets H (distant (lattice H) P (M.image (index 0 m) ∪ output m V)))
    (hr : Regular t (gas H z) Z)
    (he : ∀ c : Choice m H (pieces (lattice H) Z) T,
      ∀ A ⊆ support V, ∀ B ⊆ support (assemble c),
      Translation.Reversal.split H A ⊆ outside H Z M →
      table H b (A ∪ B) = J (l A) (o B)) :
    child m H (pieces (lattice H) Z) (outside H Z M) t z b V T =
      J (divide t (gas H z) (active H (outside H Z M) l) (support V))
        (raised m H Z t z o T) := by
  rw [child,Translation.Packet.pass,raised,map_sum]
  refine sum_congr rfl fun c _ => ?_
  obtain ⟨ha,hu,hk⟩ := separation g hv ht c
  have hs : size (V ∪ assemble c) = size V + size (assemble c) := by
    unfold size
    rw [sum_union (disjoint_choice (mem_packets.mp hv).2 (mem_packets.mp ht).1 c)]
  rw [hs,Nat.add_sub_add_left,map_smul,smul_eq_mul,
    frozen J g.positive.le ha (fun A hA => hr A (hA.trans hu)) hk (he c)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final
end
