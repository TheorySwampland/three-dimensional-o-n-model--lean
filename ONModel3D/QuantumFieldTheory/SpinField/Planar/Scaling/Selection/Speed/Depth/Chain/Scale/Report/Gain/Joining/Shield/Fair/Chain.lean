module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Fair.Matching

/-! Iterate the actual marked transfer, restoring each selected degree at the level where it entered. -/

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

open Translation.Reversal.Average (rise branches)
open Translation.Reversal (raw feeAt)

variable {U : ℕ → Finset Site} {j N : ℕ} {C K y₀ y : ℝ} {M₀ : Finset Site} {b₀ : Reading}

variable {L : Finset SlotIndex} {J : Finset SlotIndex → ℂ}

theorem Stored.matching (g : Geometry m H r u δ)
    (h₀ : Matches H U t J 0 M₀ ∅ b₀)
    (hs : ∀ j < N, ∀ M b L, Stored m H U t z M₀ b₀ j M b L →
      ∀ v ∈ branches m H (labels H U (j+1)) (M.image (index 0 m)),
      ∀ A ∈ selection H v.1 (outside H (U (j+1)) M),
        Moves m H U t z J j L A (M.image (index 0 m) ∪ output m v.2))
    (h : Stored m H U t z M₀ b₀ j M b L) (hj : j ≤ N) :
    Matches H U t J j M L b := by
  induction h with
  | start => exact h₀
  | step h hv ha ih =>
    have hn := Nat.lt_of_succ_le hj
    exact (ih hn.le).next g h.valid hv ha (hs _ hn _ _ _ h _ hv _ ha)

theorem Matches.read (h : Matches H U t J j M L b) (hl : Valid H U j L)
    (ht : T ∈ packets H (outside H (U (j+1)) M)) :
    J (append L j T) = t^degree (append L j T) * b T := by
  rw [h T ht,hl.degree_append,pow_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair
end
