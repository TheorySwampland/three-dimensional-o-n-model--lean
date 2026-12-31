module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Join.Sector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two clips preserve the exact pair of shoulders on the
measurement disk, for both strict sides. Away from that disk
the patch returns to the original floor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot.Join

open Set Real Biarc
open scoped RealInnerProductSpace

namespace Data

variable {f k : Frame} {a b h L : ℝ} {y : Space} (g : Data f k a b h L)
include g

theorem off (hy : ‖y‖ = 1) (ht : ⟪f.tangent,y⟫ ≤ -(10*L) ∨ 0 ≤ ⟪f.tangent,y⟫) :
    (patch f k a b L).agrees (Support.based f b) y := by
  have hi := Tent.score_order f (by linarith only [(abs_le.mp g.floor.2).1] : -20 ≤ b) hy
  have hh : (Tent.left f 0 L).score y ≤ f.score b y ∨ (right f).score y ≤ f.score b y := by
    rw [Tent.left_score,right_score]
    exact ht.imp (fun he => by linarith only [he,hi]) (fun he => by linarith only [he,hi])
  constructor
  · refine ⟨?_,fun he => .inl he⟩
    rintro (he|he)
    · exact he
    exact hh.elim (fun hl => lt_of_lt_of_le he.2.1 hl) (fun hr => lt_of_lt_of_le he.2.2 hr)
  refine ⟨And.left,fun he => ⟨he,.inr ?_⟩⟩
  have hn : f.score b y < 0 := (Support.mem_reverse _).mp he
  exact hh.imp (fun hl => (Support.mem_reverse _).mpr (hl.trans_lt hn))
    (fun hr => (Support.mem_reverse _).mpr (hr.trans_lt hn))

theorem clips (hy : ‖y‖ = 1) (hd : ‖y-f.base‖ ≤ 2*L) (ht : ⟪f.tangent,y⟫ < 0)
    (hf : f.score b y ≤ 0) (hk : 0 ≤ k.score a y) :
    0 < (Tent.left f 0 L).score y ∧ 0 < (right f).score y := by
  have hm : mixed f k a b y := .inl ⟨hf,hk⟩
  have hh := (g.central hy (hd.trans (by linarith only [g.size.2])) hm).1
  rw [abs_of_neg ht] at hh
  have hn := abs_real_inner_le_norm f.tangent (y-f.base)
  rw [inner_sub_right,f.tb,sub_zero,f.norm_tangent,one_mul] at hn
  have he := (abs_le.mp (g.normal_bound hy hm)).2
  have hu : 0 < ‖y-f.base‖ := lt_of_lt_of_le (abs_pos.mpr ht.ne) hn
  have hv : ‖y-f.base‖^2 ≤ 2/10^80*‖y-f.base‖ := by
    linarith only [mul_le_mul_of_nonneg_right
      (hd.trans (show 2*L ≤ 2/10^80 by linarith only [g.size.2])) hu.le]
  rw [Tent.left_score,right_score,f.score_chord _ hy]
  constructor <;> linarith only [hh,he,hu,hv,hd,(abs_le.mp hn).1,
    mul_le_mul_of_nonneg_right g.tiny hu.le]

theorem on_shoulder (hy : ‖y‖ = 1) (hd : ‖y-f.base‖ ≤ 2*L) (ht : ⟪f.tangent,y⟫ < 0) :
    (patch f k a b L).agrees (Support.based k a) y := by
  have hh := g.order hy (hd.trans (by linarith only [g.size.2]))
  have hi : 0 < f.score b y → 0 < k.score a y := by
    intro hf
    by_contra! hk
    exact hf.not_ge ((hh (.inr ⟨hk,hf.le⟩) ht.le).trans hk)
  have hj : k.score a y < 0 → f.score b y < 0 := by
    intro hk
    by_contra! hf
    exact hk.not_ge (hf.trans (hh (.inr ⟨hk.le,hf⟩) ht.le))
  constructor
  · refine ⟨fun hz => hz.elim hi And.left,?_⟩
    intro hz
    have ha : 0 < k.score a y := hz
    rcases lt_or_ge 0 (f.score b y) with hf|hf
    · exact .inl hf
    exact .inr ⟨hz,g.clips hy hd ht hf ha.le⟩
  constructor
  · rintro ⟨hf,hk⟩
    apply (Support.mem_reverse _).mpr
    by_contra! hn
    obtain ⟨hl,hr⟩ := g.clips hy hd ht ((Support.mem_reverse _).mp hf).le hn
    rcases hk with hk|hk|hk
    · exact ((Support.mem_reverse _).mp hk).not_ge hn
    · exact hl.not_ge ((Support.mem_reverse _).mp hk).le
    exact hr.not_ge ((Support.mem_reverse _).mp hk).le
  exact fun hk => ⟨(Support.mem_reverse _).mpr (hj ((Support.mem_reverse _).mp hk)),.inl hk⟩

theorem local_below (hy : ‖y‖ = 1) (hd : ‖y-f.base‖ ≤ 2*L) :
    y ∈ (patch f k a b L).below ↔
      0 < if ⟪f.tangent,y⟫ < 0 then k.score a y else f.score b y := by
  split
  next ht => exact (g.on_shoulder hy hd ht).1
  next ht => exact (g.off hy (.inr (le_of_not_gt ht))).1

theorem local_above (hy : ‖y‖ = 1) (hd : ‖y-f.base‖ ≤ 2*L) :
    y ∈ (patch f k a b L).above ↔
      (if ⟪f.tangent,y⟫ < 0 then k.score a y else f.score b y) < 0 := by
  split
  next ht => exact (g.on_shoulder hy hd ht).2.trans (Support.mem_reverse _)
  next ht => exact (g.off hy (.inr (le_of_not_gt ht))).2.trans (Support.mem_reverse _)

end Data

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot.Join
end
