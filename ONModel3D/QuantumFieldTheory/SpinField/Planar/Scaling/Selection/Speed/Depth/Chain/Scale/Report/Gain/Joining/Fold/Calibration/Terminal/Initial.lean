module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Board.Fill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Micro
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Seed
import Mathlib.Tactic.Linarith

/-! Attach the marked seed to the original observation using one spherical center per newly occupied site. -/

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

open Translation.Packet (grid grid_hit grid_link seedRegister seed_current)
open Translation.Attach (starts)

theorem seed_linked (hH : 0 ≤ H) (hs : W ∈ starts (grid X hH) (seedRegister m S) X) :
    Linked H S W := by
  intro V hv hn
  obtain ⟨x,hx,he⟩ := (mem_filter.mp hs).2 V hv hn
  refine ⟨x,hx,?_⟩
  rcases he with hi|⟨y,hy,hn,hi⟩
  · rw [seed_current] at hi
    obtain ⟨y,hy,hd⟩ := ((grid_hit hH).mp hi).2
    exact ⟨y,mem_union_left _ hy,hd⟩
  exact ⟨y,mem_union_right _ (mem_sdiff.mpr ⟨hy,hn⟩),((grid_link hH).mp hi).2⟩

theorem mark_network (h : w.Marks a j S) (hw : Linked H S W)
    (hk : 1 ≤ K) (hh : 32*H+32 ≤ K) :
    ∃ b, Growth a b (W.card * tax K) ∧ w.Marks b j (S ∪ W) := by
  induction W using Finset.strongInductionOn generalizing S a with
  | _ W ih =>
    rcases W.eq_empty_or_nonempty with rfl|hn
    · exact ⟨a,by simpa using Growth.identity a,by simpa using h⟩
    obtain ⟨x,hx,y,hy,hd⟩ := hw W Subset.rfl hn
    simp at hy
    obtain ⟨i,hi,he⟩ := h y hy
    have hp := w.positive_pitch j
    have hu : dist (w.atCell j x) (a.point i) ≤ K*w.pitch j := by
      rw [hi]
      rw [← dist_eq_norm] at hd
      refine (w.dist_cell ..).trans ?_
      have hl := mul_le_mul_of_nonneg_left hd (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) hp.le)
      linarith only [hl,hp,mul_le_mul_of_nonneg_right hh hp.le]
    have hg := grow a i (w.norm_cell j x) hp (he.trans (le_mul_of_one_le_left hp.le hk)) hu hk
    have hg' : w.Marks (a.add (Cloud.root (w.atCell j x) hp)) j (insert x S) := by
      intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact ⟨Sum.inr (),rfl,le_rfl⟩
      exact hg.preserve (h _ hz)
    obtain ⟨c,hc,hc'⟩ := ih _ (erase_ssubset hx) hg' (hw.erase x)
    rw [show insert x S ∪ W.erase x = S ∪ W by
      rw [insert_union,← union_insert,insert_erase hx]] at hc'
    refine ⟨c,(hg.trans hc).raise ?_,hc'⟩
    have hcard : (W.card:ℝ) = 1 + (W.erase x).card := by
      rw [add_comm]
      exact_mod_cast (card_erase_add_one hx).symm
    rw [hcard,add_mul,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct
end
