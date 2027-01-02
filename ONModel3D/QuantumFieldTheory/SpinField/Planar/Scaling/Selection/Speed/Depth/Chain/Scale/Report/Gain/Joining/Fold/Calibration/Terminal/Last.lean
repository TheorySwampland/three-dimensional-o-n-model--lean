module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Terminal.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Measure.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Board.Top
import Mathlib.Tactic.Linarith

/-! Charge the final independent packet through one descendant of a marked site in the unit cube. -/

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
open Acceleration.Register (support size mem_support)
open Fair (SlotIndex degree)
open Translation.Packet (outside outside_subset packets mem_packets)
open Translation.Reversal.Direct (domain domain_last domain_child)

variable {κ : Type} {F : Frame κ} {l : ℕ} (g : Scheme F u r H δ m l)
    {L : Finset SlotIndex} {T : Finset (Finset Site)}

theorem final_anchor (h : w.Guard a 0 S) (hs : (S ∩ domain m N 1).Nonempty)
    (hw : 2 ≤ (width m:ℝ)) :
    ∃ z ∈ box 1, w.Guard a N {z} := by
  have hx : ∀ i ≤ N, ∃ z ∈ domain m N (i+1), w.Guard a i {z} := by
    intro i hi
    induction i with
    | zero =>
      obtain ⟨z,hz⟩ := hs
      refine ⟨z,(mem_inter.mp hz).2,fun x he => ?_⟩
      rw [mem_singleton.mp he]
      exact h _ (mem_inter.mp hz).1
    | succ i ih =>
      obtain ⟨z,hz,hh⟩ := ih (by omega)
      exact ⟨_,(domain_child (m := m) hi z).mp hz,by simpa using hh.up hw⟩
  simpa only [domain_last] using hx N le_rfl

theorem final_subset (ht : T ∈ packets H (outside H (domain m N (N+1)) M)) :
    Acceleration.Register.support T ⊆ box 1 := by
  rw [domain_last] at ht
  intro x hx
  obtain ⟨Y,hY,hy⟩ := Acceleration.Register.mem_support.mp hx
  exact mem_powerset.mp (mem_filter.mp
    (outside_subset _ _ _ ((mem_packets.mp ht).1 hY))).1 hy

include g in
theorem Delivered.cloud (h : Delivered m H (domain m N) N S L)
    (h₀ : w.Guard a 0 S) (ht : ∃ z ∈ box 1, w.Guard a N {z})
    (hk : 1 ≤ K) (hH : 32*H+32 ≤ K) (hb : 64*(width m:ℝ) ≤ K) (hf : 96 ≤ K) :
    ∃ b, Growth a b ((2*(degree L:ℝ))*tax K) ∧ Holds w b L := by
  obtain ⟨M,L₁,hr,T,hT,rfl⟩ := h
  obtain ⟨c,hc,_,hl⟩ := hr.cloud g h₀ hk hH hb
  obtain ⟨z,hz,hz'⟩ := ht
  obtain ⟨b,he,hm⟩ := (hz'.preserve hc).top (singleton_nonempty z)
    (singleton_subset_iff.mpr hz) (final_subset hT) hk (by norm_num; exact hf)
  refine ⟨b,(hc.trans he).raise ?_,(hl.preserve he).next hm⟩
  rw [hr.valid.degree_append,Nat.cast_add,(mem_packets.mp hT).2.support_card,← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [Nat.cast_nonneg (α := ℝ) (size T)])
    (tax_nonneg hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct
end
