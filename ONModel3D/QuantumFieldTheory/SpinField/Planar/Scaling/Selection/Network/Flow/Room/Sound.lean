module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Branch
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Each opening strictly decreases the occupied grid. The depth therefore suffices before and after refining magnetic legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}
variable {κ : Type} {F : Frame κ} {b : Fin F.ends.count} {z : Fin w.1}
variable {N : Tuning κ}
open scoped Topology

variable {S : Finset Volume.Space}

namespace Ample

variable (h : Ample F N K) (hf : Fit F) (hp : Slot.Placement F (1/3))
include h hf hp

theorem opens (hg : Covers S) (hq : ∃ p : ℤ, q.2.val = F.period^p)
    (hw : F.Tuned w) (hb : Buffered F.protect F.ratio.val q w)
    (hn : (trace F.protect F.ratio.val q S w).card ≤ n) : Opens F K n (w,q) := by
  induction n generalizing w with
  | zero =>
    rw [Opens]
    have he : tag (w,q) ∉ F.blocked := by
      intro hm
      exact Nat.not_lt_zero _ ((consume_at hf hb hm hg).trans_le hn)
    exact h.terminal hf hp ⟨hb.legal,hw,hq,fit_at hf hb he⟩
  | succ n ih =>
    rw [Opens]
    split
    · rename_i hm
      obtain ⟨hm₁,hm₂⟩ := blocked_at hm
      obtain ⟨z,hz⟩ := cut_at hf hb.legal hm₁
      let j := (Nat.unpair (firstMark F.protect F.ratio (w,q))).2
      have hc : Cut F.protect F.ratio.val w (F.gate (tag (w,q))) j z := hz
      have hd := hc.proper_drop hw
      have hl : (trace F.protect F.ratio.val q S (F.dropped (tag (w,q))).1).card ≤ n :=
        Nat.le_of_lt_succ ((consume_at hf hb hm hg).trans_le hn)
      refine ⟨⟨hb.legal,hw⟩,hq,hm₁,hc.power hw,hd,hc.proper_closed hf hp hw,?_,
        hc.split_price hf hb hm₂ h,ih hd.tuned (hb.drop hc) hl,?_⟩
      · exact charge (((hc.drop_loss q).fixed F.ratio_ge F.cost_pos
          (show |(1:ℝ)| ≤ 1 by norm_num)).mono F.ratio.property F.cost_pos h.bounds.drop)
      intro i k hi
      exact ih (hc.proper_closed hf hp hw i k).tuned (hc.buffered_closed hf hb hm₂ i k hi)
        ((Finset.card_le_card (trace_closed F S w q i k)).trans hl)
    · rename_i he
      exact h.terminal hf hp ⟨hb.legal,hw,hq,fit_at hf hb he⟩

theorem soundAt (hq : ∃ p : ℤ, q.2.val = F.period^p) (hw : F.Tuned w)
    (he : Entry F.protect F.ratio.val q (F.finer N.finer) w) : SoundAt F N K (w,q) := by
  obtain ⟨S,hg,hs⟩ := h.margins.grid
  have hc (v : Family) : (trace F.protect F.ratio.val q S v).card ≤ N.depth :=
    (Finset.card_filter_le _ _).trans_eq hs.symm
  exact ⟨⟨he.legal,hw⟩,hq,h.bounds.one,fun hz => h.opens hf hp hg hq hw (he.before hz) (hc w),
    fun _ => h.refine hf he,fun _ => h.opens hf hp hg hq (tuned_yield hw q N.finer)
      (he.after (of_fit hf).pos.le) (hc _)⟩

end Ample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
