module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Direct.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Transfer

/-! Every frozen entry that occurs on either side of a transfer is delivered by some initial segment of the same route. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct

open Finset Filter Metric
open Fair (SlotIndex append Valid degree payment)
open Acceleration.Register (Geometry size support)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Translation.Packet (Reading packets mem_packets labels outside restore)
open Translation.Reversal (feeAt inserted)
open Translation.Reversal.Normalize (punctured)
open Translation.Reversal.Average (branches)
open Turn.Draw (Marked output Choice assemble)
open scoped Classical Topology

variable {m j N : ℕ} {r u δ H C K s : ℝ} {t : ℂ}
    {U : ℕ → Finset Site} {M₀ M W : Finset Site}
    {T : Finset (Finset Site)} {v : Marked} {b b₀ : Reading} {L : Finset SlotIndex}
    {J : Finset SlotIndex → ℂ → ℂ} {y : ℝ → Finset SlotIndex → ℂ}
    {x : ℝ → Reading} {a : ℂ → Reading}

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

def Prefix (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (N : ℕ)
    (M₀ : Finset Site) (L : Finset SlotIndex) : Prop :=
  ∃ j ≤ N, Delivered m H U j M₀ L

theorem Prefix.valid (h : Prefix m H U N M₀ L) : Valid H U (N+1) L := by
  obtain ⟨j,hj,h⟩ := h
  exact fun i hi => ⟨(h.valid i hi).1.trans (Nat.succ_le_succ hj),(h.valid i hi).2⟩

theorem Prefix.complete (h : Prefix m H U N M₀ L) : Fair.Complete H L := by
  obtain ⟨_,_,h⟩ := h
  exact h.complete

theorem Route.finish (h : Route m H U M₀ j M L) (hj : j ≤ N)
    (ht : T ∈ packets H (outside H (U (j+1)) M)) :
    Prefix m H U N M₀ (append L j T) :=
  ⟨j,hj,M,L,h,T,ht,rfl⟩

theorem Route.both (h : Route m H U M₀ j M L) (hj : j < N)
    (g : Geometry m H r u δ)
    (hv : v ∈ branches m H (labels H U (j+1)) (M.image (index 0 m)))
    (ha : v.1 ⊆ outside H (U (j+1)) M)
    (ht : T ∈ packets H (outside H (U (j+2)) (parent m M v))) :
    Prefix m H U N M₀ (append (append L j v.1) (j+1) T) ∧
      ∀ c : Choice m H (labels H U (j+1)) T,
        Prefix m H U N M₀ (append L j (v.1 ∪ assemble c)) :=
  ⟨(h.step hv ha).finish hj ht,fun c => h.finish hj.le (allowed g hv ha ht c)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct
end
