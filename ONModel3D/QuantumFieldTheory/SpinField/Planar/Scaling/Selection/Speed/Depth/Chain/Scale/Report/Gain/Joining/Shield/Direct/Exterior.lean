module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Direct.Route

/-! Every exterior choice stays disjoint from the frozen marks, including their fine preimages. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct

open Finset
open scoped Classical
open Fair (SlotIndex append Valid degree payment)
open Acceleration.Register (Geometry size support)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Translation.Packet (Reading packets mem_packets labels outside restore)
open Translation.Reversal (feeAt)
open Translation.Reversal.Average (branches)
open Turn.Draw (Marked output Choice assemble)

variable {m j N : ℕ} {r u δ H C K : ℝ} {t : ℂ}
    {U : ℕ → Finset Site} {M₀ M : Finset Site}
    {T : Finset (Finset Site)} {v : Marked} {b b₀ : Reading}
    {J : Finset SlotIndex → ℂ} {L : Finset SlotIndex}

theorem allowed (g : Geometry m H r u δ)
    (hv : v ∈ branches m H (labels H U (j+1)) (M.image (index 0 m)))
    (ha : v.1 ⊆ outside H (U (j+1)) M)
    (ht : T ∈ packets H (outside H (U (j+2)) (parent m M v)))
    (c : Choice m H (labels H U (j+1)) T) :
    v.1 ∪ assemble c ∈ packets H (outside H (U (j+1)) M) := by
  have hp := Fair.branch_packet hv
  have hc := Fair.packet g (mem_packets.mp ht).2 c
  obtain ⟨hs,_,hk⟩ := Fair.separation (P := labels H U (j+2)) (M := M)
    (Z := U (j+1)) (v := v) g hp ht c
  have hs' : (Acceleration.Register.lattice H).Apart (Acceleration.Register.support v.1) (Acceleration.Register.support (assemble c)) := hs
  have he := split_union g.positive.le hs'
  rw [Translation.Reversal.split_support (mem_packets.mp hp).2,
    Translation.Reversal.split_support hc] at he
  refine mem_packets.mpr ⟨union_subset ha ?_,?_⟩
  · rw [← Translation.Reversal.split_support hc]
    exact hk _ Subset.rfl
  rw [← he]
  exact Translation.Reversal.split_packet g.positive.le _

def Moves (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (J : Finset SlotIndex → ℂ)
    (j : ℕ) (L : Finset SlotIndex) (v : Marked) (M : Finset Site) : Prop :=
  ∀ T ∈ packets H (outside H (U (j+2)) (parent m M v)),
    J (append (append L j v.1) (j+1) T) =
      ∑ c : Choice m H (labels H U (j+1)) T, Turn.Draw.cost c •
        J (append L j (v.1 ∪ assemble c))

structure Exact (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (t : ℂ) (N : ℕ)
    (M₀ : Finset Site) (b₀ : Reading) (J : Finset SlotIndex → ℂ) : Prop where
  initial : Fair.Matches H U t J 0 M₀ ∅ b₀
  step : ∀ j < N, ∀ M L, Route m H U M₀ j M L →
    ∀ v ∈ branches m H (labels H U (j+1)) (M.image (index 0 m)),
    v.1 ⊆ outside H (U (j+1)) M → Moves m H U J j L v M

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct
end
