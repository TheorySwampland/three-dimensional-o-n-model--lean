module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ancestor.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.LocalList
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cut.Request
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep the initial path diameter in the request ledger. A sub-batch
inherits the recorded horizon of the whole list. A singleton may
take its own physical scale and needs no long path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Physical.Ancestor

open Shield.Lattice (Mesh Space Archive Folder size size_pos size_strict size_later directory point)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Layer (Room Spot ScaleMap)
open Layer.Issue (source)

variable {T U Y : Type} [Fintype U] [DecidableEq U] [DecidableEq Y]
    {R c p a : ℝ} {K m ℓ n d N k b r₀ : ℕ}
    {G : Shield.Lattice.Mesh T R K} {A : Archive U} {D : Archive Y}
    {F : Folder G A p a} {S I : Finset T} {V : Finset Y}
    {M : Layout T} {L : Experiment.Layout m} {q : T → Spot L n}
    {π₀ : ScaleMap G c r₀} {g : Room q G π₀ M} {E : Epoch L q M N k d}
    {ha : (I : Set T).Pairwise M.apart}


open Shield.Lattice (LocalList localPlan local_batch)

variable {v s C δ ε : ℝ} {pivot last h : ℕ}

def Packed (F : Folder G A p a) (v s : ℝ) (I : Finset T) (b w : ℕ) :=
  (∀ i ∈ I, b ≤ F.level i) ∧
  ((F.stamp b).book G.balls I).card ≤ 4*w*I.card ∧
  (∀ i ∈ I, ∀ j ∈ I,
    dist (G.center i) (G.center j) + G.width i + G.width j ≤
      if b = 0 then 3*v else F.height b) ∧
    (b = 0 → v ≤ 1024*s*I.card)

theorem packed_batch (hb : Batch (localPlan G (F.layout pivot last C) F.height v s) b S)
    (hi : I ⊆ S) (hm : S.card ≤ 2*I.card) (hs : 0 ≤ s) :
    Packed F v s I b (F.layout pivot last C).width := by
  obtain ⟨hx,hy⟩ := local_batch hb
  refine ⟨fun i hi' => hx.later i (hi hi'),?_,
    fun i hi' j hj => hy.close i (hi hi') j (hi hj),fun he => ?_⟩
  · have hu : (F.stamp b).book G.balls I ⊆ (F.stamp b).book G.balls S := by
      intro u hu
      obtain ⟨i,hi',hu⟩ := mem_biUnion.mp hu
      exact mem_biUnion.mpr ⟨i,hi hi',hu⟩
    refine (card_le_card hu).trans (hx.count.trans ((Nat.mul_le_mul_left _ hm).trans_eq ?_))
    ring
  refine (hy.many he).trans ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm)
    (show 0 ≤ 512*s by positivity)).trans_eq ?_)
  push_cast
  ring

theorem packed_single {i : T} (hi : 0 < F.level i)
    (ht : F.height (F.level i) = 2 * G.width i) :
    Packed F v s {i} (F.level i) (F.layout pivot last C).width := by
  have hn : (F.stamp (F.level i)).horizon ≤
      (F.stamp (F.level i)).ratio * G.balls.radius i := by
    change F.height (F.level i) ≤ a * G.balls.radius i
    rw [ht]
    exact le_trans (by linarith only [G.wide i,G.width_pos i])
      (le_mul_of_one_le_left (G.balls.positive i).le (by linarith only [F.wide]))
  have hh := (F.stamp (F.level i)).shallow (G.center i) _ (G.balls.positive i) hn
  refine ⟨by simp,?_,?_,fun he => (hi.ne' he).elim⟩
  · rw [Ledger.Stamp.book,singleton_biUnion,card_singleton,mul_one]
    refine hh.trans ?_
    change (F.stamp 0).fee ≤ 4*((F.stamp 0).localCost C + 2*(F.stamp 0).fee)
    omega
  intro u hu w hw
  rw [mem_singleton.mp hu,mem_singleton.mp hw,dist_self,ite_eq_right hi.ne',ht]
  exact le_of_eq (by ring)

theorem horizon
    (hr : Cut.Request (localPlan G (F.layout pivot last C) F.height v s) h c ε I δ)
    (hs : 0 ≤ s) (hl : ∀ i, 0 < F.level i)
    (ht : ∀ i, F.height (F.level i) = 2 * G.width i) :
    ∃ b ≤ pivot, Packed F v s I b (F.layout pivot last C).width := by
  cases hr with
  | batch h hi _ hm _ _ => exact ⟨_,h.above,packed_batch h hi hm hs⟩
  | single hi _ => exact ⟨_,hi.le,packed_single (hl _) (ht _)⟩

end Physical.Ancestor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
