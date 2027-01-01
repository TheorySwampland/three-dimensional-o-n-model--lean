module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Pass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Branch

/-! Only the values of a real observation on surviving packets need to be represented by the marked graph. -/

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


open Translation.Reversal (rise descend Legal Final)
open Translation.Packet (branches remainder nextMark scale)
variable {U : ℕ → Finset Site} {j N : ℕ} {z b : Reading}
    {w : ℕ → Finset Site → ℂ} {α : ℂ}

def Matches (H : ℝ) (D : Finset (Finset Site)) (b b' : Reading) :=
  ∀ T ∈ packets H D, b T = b' T

theorem Matches.table_eq {b' : Reading} (h : Matches H D b b') (hH : 0 ≤ H)
    (hp : Translation.Reversal.split H X ⊆ D) : table H b X = table H b' X :=
  h _ (mem_packets.mpr ⟨hp,split_packet hH _⟩)

theorem available (g : Geometry m H r u δ)
    (hv : V ∈ packets H (pieces (lattice H) Z))
    (ht : T ∈ packets H (distant (lattice H) P (M.image (index 0 m) ∪ output m V)))
    (c : Choice m H (pieces (lattice H) Z) T)
    (ha : A ⊆ support V) (hb : B ⊆ support (assemble c))
    (hd : Translation.Reversal.split H A ⊆ outside H Z M) :
    Translation.Reversal.split H (A ∪ B) ⊆ outside H Z M := by
  obtain ⟨h,_,hs⟩ := separation g hv ht c
  rw [split_union g.positive.le (h.restrict ha hb)]
  exact union_subset hd (hs B hb)

theorem branch_packet (h : V ∈ branches m H S S M) : V ∈ packets H S :=
  (mem_filter.mp h).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final
end
