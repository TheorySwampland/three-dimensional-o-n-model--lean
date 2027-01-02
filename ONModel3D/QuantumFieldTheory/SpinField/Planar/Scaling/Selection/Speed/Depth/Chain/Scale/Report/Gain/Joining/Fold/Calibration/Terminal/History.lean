module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Terminal.Step

/-! Transport all frozen markers until the last row without charging rows that only carry old positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct

open Finset
open Spherical.Atlas.Gap.Branch (Window)
open Seed.Cap.Occupied.History (Cloud)
open Seed.Cap.Occupied.History.Cloud (Growth tax grow tax_nonneg)
open Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join (Linked)
open Stress.Fixed.Construction.Mesh.Root.Block (width index)
open scoped Classical

variable {m j N : ℕ} {H r u δ K : ℝ} {S W X Y M : Finset Site}
    {w : Window m} {a b : Cloud}

set_option maxHeartbeats 1100000

open Network.Flow (Frame)
open Acceleration.Cluster (Scheme)
open Fair (SlotIndex append degree)

variable {κ : Type} {F : Frame κ} {l : ℕ} (g : Scheme F u r H δ m l)
    {U : ℕ → Finset Site} {L : Finset SlotIndex}

include g in
theorem Route.cloud (h : Route m H U S j M L)
    (h₀ : w.Guard a 0 S)
    (hk : 1 ≤ K) (hH : 32*H+32 ≤ K) (hb : 64*(width m:ℝ) ≤ K) :
    ∃ b, Growth a b ((2*(degree L:ℝ))*tax K) ∧
      w.Guard b j M ∧ Holds w b L := by
  induction h with
  | start =>
    exact ⟨a,by simpa [degree] using Growth.identity a,h₀,fun _ hi => (notMem_empty _ hi).elim⟩
  | @step j M L v hr hv _ ih =>
    obtain ⟨c,hc,hg,hl⟩ := ih
    obtain ⟨b,he,hm,hv'⟩ := mark_step g hg hv hk hH hb
    refine ⟨b,?_,hm,(hl.preserve he).next hv'⟩
    rw [hr.valid.degree_append,Nat.cast_add,mul_add,add_mul]
    exact hc.trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct
end
