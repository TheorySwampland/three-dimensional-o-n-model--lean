module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Middle.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Rail.Bracket
import Mathlib.Tactic.Linarith

/-! Assemble each fixed interior reading into the same three-cut
comparison used near the true endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle

open Set Real Biarc Tip Wing
open Refined.Latitude (belt widths sin_pos_belt)
open scoped RealInnerProductSpace
open scoped Classical

open Strong.Hinge (arc)
open Rail (Bracket slab common pair upper)
open Pivot.Tent (score_order)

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

theorem floor : slab f (4*w) s₀ ⊆ P := by
  intro x hx
  have hs : -8 ≤ s₀ := by linarith only [(right_bend p.loc.radius).1]
  exact .inl ((p.old_cap hx.1).mpr (hx.2.elim
    (fun h₀ => lt_of_lt_of_le h₀ (score_order _ hs (stereo_unit _))) And.right))

theorem fixed {c : ℝ} (hc : c+1 ≤ 8)
    (hz : z ∈ upper P (remote (θ,r) h d) f g (4*w) w b₀ (c,s₀))
    (hx : 0 < coord f Y) : z ∈ arc f 8 := by
  have hs : s₀+1 ≤ 8 := by linarith only [(right_bend p.loc.radius).2]
  rcases hz with hz|hz
  · have h₀ := hz.1.resolve_right fun h₀ =>
      disjoint_left.mp (p.loc.away p.short.1 p.step.time.le) h₀ hz.2
    have h' : z ∈ tube (θ,r) 0 h := by
      by_contra hn
      linarith only [(p.beyond hz.2 (.inl h₀) hn).1,p.loc.inc,hx]
    exact ((p.old_cap hz.2).mp h').trans_le
      (score_order f (by linarith only [hs] : s₀ ≤ 8) (stereo_unit z))
  have he : 11*d < (g).score 8 Y := by
    rcases guard_of_lower hz with ⟨_,hr⟩|⟨_,hr⟩
    · exact hr.rise p.step (stereo_unit z) hc
    exact hr.rise p.step (stereo_unit z) hs
  have hh := (abs_le.mp (a.score_error θ r k (stereo_unit z)
    (by norm_num : |(8:ℝ)| ≤ 10))).2
  exact show 0 < (f).score 8 Y by linarith only [he,hh,p.speed]

theorem low {c : ℝ} (hc : c+1 ≤ s₀) (ha : -8+1 ≤ c)
    (hb : |c| ≤ 10) : (common P f (4*w) s₀ ∩ (g).disk (2*w)) ∪ X ⊆
      (g).upper (c,s₀) w b₀ := by
  rintro x (⟨(hz|hz),hx⟩|hz)
  · rcases hz.2 with he|he
    · have h₀ : Reach g w b₀ c (stereo x) :=
        Reach.lowered p.step (stereo_unit x) ha hb p.speed he
      exact h₀.both (h₀.mono (by linarith only [hc])) hx p.width_pos
    exact p.right hb hx (.inl (p.floor ⟨hz.1,.inr he⟩)) he.1
  · exact p.right hb hx (.inl hz.1.1) hz.2
  exact p.right hb (p.inside hz) (.inr hz) (p.moving hz)

theorem high {c : ℝ} (hc : s₀ ≤ c) :
    ((P ∪ remote (θ,r) h d) ∩ (g).disk (2*w)) ∪ X ⊆ (g).upper (c,s₀) w b₀ := by
  intro x hx
  have hz : x ∈ (g).disk (2*w) := hx.elim And.right p.inside
  have hi : x ∈ P ∪ X := hx.imp_left fun h₀ =>
    h₀.1.resolve_right fun he =>
      disjoint_left.mp (p.loc.away p.short.1 p.step.time.le) he (p.contained hz)
  have h₀ := p.covered hz hi
  exact (h₀.mono hc).both h₀ hz p.width_pos

theorem bracket : Rail.Bracket P (remote (θ,r) h d) X f g (4*w) s₀ (L*d) w b₀
    (Rail.pair 1 (-6) (θ,r)) (Rail.pair 1 6 (θ,r)) := by
  have he := abs_le.mp (left_bend (e := 1) (by norm_num) p.loc.angle p.loc.radius)
  obtain ⟨h₁,h₂⟩ := right_bend p.loc.radius
  let c := (bends 1 θ r).1
  have hc : c + (-6) + 1 ≤ s₀ := by unfold c; linarith only [he.2,h₁]
  have hu : |c+6| ≤ 10 := by unfold c; exact abs_le.mpr ⟨by linarith only [he.1],by linarith only [he.2]⟩
  refine ⟨p.loc.visible 0,p.loc.visible k,by linarith only [p.loc.tiny],
    by linarith only [p.loc.tiny],fun _ hz => p.contained hz,p.floor,
    fun _ hz => p.before hc hz,fun _ hz => p.after hu hz.1 hz.2,
    disjoint_left.mpr fun _ hz _ => disjoint_left.mp (p.loc.away p.short.1 p.step.time.le) hz.1 hz.2,
    fun _ hz => p.moving hz,fun _ hz => p.inside hz,?_,
    fun _ hz hx => p.fixed (c := c+6) (by unfold c; linarith only [he.2]) hz hx,
    p.low (c := c+(-6)) hc (by unfold c; linarith only [he.1])
      (by unfold c; exact abs_le.mpr ⟨by linarith only [he.1],by linarith only [he.2]⟩),
    p.high (c := c+6) (by unfold c; linarith only [he.1,h₂])⟩
  rintro x (hz|hz)
  · exact ⟨hz.1.2,.inr ⟨hz.2,p.increase hz.1.2 (.inl hz.1.1)⟩⟩
  have hx := p.contained (p.inside hz)
  exact ⟨hx,.inr ⟨p.moving hz,p.increase hx (.inr hz)⟩⟩

end Pass

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle
end
