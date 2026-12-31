module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Middle.Lower
import Mathlib.Tactic.Linarith

/-! On a later pass the exposed arc at the new longitude already
contains the whole observation. At the first pass use the extra
central width to cover the initial increment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle

open Set Real Biarc Tip Wing
open Refined.Latitude (belt widths sin_pos_belt)
open scoped RealInnerProductSpace
open scoped Classical

section

variable {k : Frame} {x : ℂ} {w b c r : ℝ}

theorem Reach.mono (h : Reach k w b c (stereo x)) (hr : c ≤ r) :
    Reach k w b r (stereo x) := by
  have hi := Pivot.Tent.score_order k hr (stereo_unit x)
  exact h.imp (fun he => he.trans_le hi) (fun he => ⟨he.1,he.2.trans_le hi⟩)

theorem Reach.both (h : Reach k w b c (stereo x)) (g : Reach k w b r (stereo x))
    (hx : x ∈ k.disk (2*w)) (hb : 0 < b) : x ∈ k.upper (c,r) w b := by
  refine ⟨hx,?_⟩
  have hn : -b < 0 := neg_neg_of_pos hb
  rcases h with h|h <;> rcases g with g|g
  · exact .inl (.inl ⟨h,g⟩)
  · exact .inr ⟨(g).1,.inl ⟨hn.trans h,(g).2⟩⟩
  · exact .inr ⟨h.1,.inl ⟨h.2,hn.trans g⟩⟩
  exact .inr ⟨h.1,.inl ⟨h.2,(g).2⟩⟩

theorem Reach.right (h : Reach k w b r (stereo x)) (hx : x ∈ k.disk (2*w))
    (hc : 0 < coord k (stereo x)) (c : ℝ) : x ∈ k.upper (c,r) w b := by
  refine ⟨hx,?_⟩
  exact h.imp (fun hr => .inr (.inr ⟨hc,hr⟩)) (fun hr => ⟨hr.1,.inr (.inr ⟨hc,hr.2⟩)⟩)

end

namespace Pass

variable {a : Axis} {θ r q w t u h d L k : ℝ} {z : ℂ} (p : Pass a θ r q w t u h d L k)
include p

local notation "f" => a.old θ r
local notation "g" => a.frame θ r k
local notation "Y" => stereo z
local notation "P" => view θ r q h d t
local notation "U" => view θ r q h d u
local notation "X" => new θ r q h d t u
local notation "s₀" => bend r
local notation "b₀" => Frame.width w (L*d)

theorem width_pos : 0 < b₀ := by linarith only [p.step.width,p.step.time]

theorem old_score (hz : z ∈ (g).disk (2*w)) (hi : z ∈ tube (θ,r) 0 h) :
    0 < (g).score s₀ Y := by
  rcases p.mode with h₀|h₀
  · rw [h₀.2]
    exact (p.old_cap (p.contained hz)).mp hi
  have hk : k ≤ 0 := by linarith only [h₀.2,p.step.time]
  apply (p.cap (p.contained hz) hk).mp
  rw [h₀.2]
  exact front_tube (z := (θ,r)) (q := 0) p.step.time.le (.inl hi)

theorem covered (hz : z ∈ (g).disk (2*w)) (hi : z ∈ P ∪ X) : Reach g w b₀ s₀ Y := by
  have hf := p.contained hz
  rcases p.mode with h₀|h₀
  · rcases hi with h'|h'
    · rw [h₀.1,view_first] at h'
      exact .inl (p.old_score hz h')
    refine .inr ⟨p.inner h',?_⟩
    rw [h₀.2,a.axis_score _ _ _ _ p.loc.sin_pos.ne',lt_div_iff₀ p.loc.sin_pos]
    linarith only [(p.added h').1.high,
      mul_le_mul_of_nonneg_left (radius_bounds p.loc.radius).1 p.width_pos.le,p.step.width,p.step.time]
  have hk : k ≤ 0 := by linarith only [h₀.2,p.step.time]
  apply Or.inl
  apply (p.cap hf hk).mp
  rw [h₀.2]
  exact hi.elim (fun h₀ => view_tube p.step.time.le h₀)
    (fun h' => view_tube p.step.time.le h'.1)

theorem right {c : ℝ} (hc : |c| ≤ 10) (hz : z ∈ (g).disk (2*w))
    (hi : z ∈ P ∪ X) (hx : coord f Y < 0) : z ∈ (g).upper (c,s₀) w b₀ := by
  have he := p.covered hz hi
  by_cases hy : 0 < coord g Y
  · exact he.right hz hy c
  have ht := (abs_le.mp ((a.tangent_error θ r k (stereo_unit z)).trans p.speed)).1
  have hv : |coord g Y| ≤ d := abs_le.mpr
    ⟨by linarith only [ht,hx],(le_of_not_gt hy).trans p.step.time.le⟩
  have h₀ : z ∈ tube (θ,r) 0 h := by
    by_contra hn
    exact hy (p.beyond (p.contained hz) hi hn).2
  obtain ⟨h₁,h₂⟩ := right_bend p.loc.radius
  have hsmall : ‖Y-(g).base‖ < 2*w := hz
  exact (Reach.cross p.step (stereo_unit _) (by linarith only [hsmall,p.loc.tiny])
    hv (abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩) hc
      (p.old_score hz h₀)).both he hz p.width_pos

end Pass

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle
end
