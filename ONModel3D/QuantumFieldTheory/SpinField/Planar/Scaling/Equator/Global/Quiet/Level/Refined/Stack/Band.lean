module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Moving
import Mathlib.Tactic.Linarith

/-! Both clipped changes lie strictly between supports away from the contact strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

open Set Metric Real
open Bow.Fan (Chart Rim Wide Sweep)
open Latitude (widths belt)
open scoped ComplexConjugate

variable {g : Chart} {r b β θ : ℝ}
    {C h U : ℝ} {z : ℂ} {X Y : ℝ → Set ℂ}

open Bow.Fan (reach side direction)
open scoped RealInnerProductSpace


def differs (A B : Set ℂ) := (A \ B) ∪ (B \ A)

def contested (g : Chart) (r : ℝ) (A B : Set ℂ) :=
  differs A (g.disk r) ∪ differs B (g.disk r)

def aperture (C β : ℝ) := 16*(C*β)

theorem narrowed (s : Sweep C β X Y g) (hC : 0 < C) (hβ : 0 < β)
    (hw : 0 < h) (hr : r ∈ widths) (hz : z ∈ contested g r (Edge.cut C h g X r) (Edge.cut C h g Y r)) :
    h ≤ reach (g.start r) (g.finish r) z ∧
    |dist z (g.center r) - g.radius r| ≤ C*β*reach (g.start r) (g.finish r) z := by
  obtain ⟨hb,ha,_⟩ := Edge.radii hw C r
  have ha' : h ≤ Edge.deep C h r := by linarith only [ha,hb,hw]
  have ht : 0 ≤ C*β*reach (g.start r) (g.finish r) z :=
    mul_nonneg (mul_pos hC hβ).le (le_min dist_nonneg dist_nonneg)
  have H := s.rim r hr
  have aux {V : ℝ → Set ℂ} (hv : V = X ∨ V = Y)
      (hd : z ∈ differs (Edge.cut C h g V r) (g.disk r)) :
      h ≤ reach (g.start r) (g.finish r) z ∧
      |dist z (g.center r) - g.radius r| ≤ C*β*reach (g.start r) (g.finish r) z := by
    obtain ⟨hk,hh⟩ := Edge.clip_gap (R := g.disk r) (X := V r) ha' hb hd
    refine ⟨hk,abs_le.mpr ?_⟩
    rcases hh with h₁|h₁
    · have hi := not_lt.mp (mt mem_ball.mpr h₁.2)
      refine ⟨by linarith only [hi,ht],H.high _ ?_⟩
      rcases hv with rfl|rfl
      · exact .inl h₁.1
      exact .inr h₁.1
    have hi := mem_ball.mp h₁.1
    have hn : z ∉ X r ∩ Y r := by
      intro hb
      apply h₁.2
      rcases hv with rfl|rfl
      · exact hb.1
      exact hb.2
    exact ⟨by linarith only [H.low z hn],by linarith only [ht,hi]⟩
  exact hz.elim (aux (.inl rfl)) (aux (.inr rfl))

structure Band (g : Chart) (r b U : ℝ) (A B : Set ℂ) : Prop where
  restricted : ∀ z ∈ contested g r A B,
    0 < |ordinate g r z| ∧ U ≤ |ordinate g r z| / 2 ∧
      |level g r z| < b*|ordinate g r z|
  first_side : ∀ z ∈ A \ B, 0 < ordinate g r z
  last_side : ∀ z ∈ B \ A, ordinate g r z ≤ 0

theorem band (s : Sweep C β X Y g) (w : Wide θ g)
    (hC : 0 < C) (hβ : 0 < β) (hc : C*β ≤ 1/100) (hw : 0 < h)
    (hr : r ∈ widths) : Band g r (aperture C β) (h/8)
      (Edge.cut C h g X r) (Edge.cut C h g Y r) := by
  have v := sites s w hr
  refine ⟨?_,fun z hz => (v.side_iff z).mp ((s.rim _ hr).first (Edge.clip_sdiff hz)),
    fun z hz => le_of_not_gt fun hp =>
      (s.rim _ hr).second (Edge.clip_sdiff hz) ((v.side_iff z).mpr hp)⟩
  intro z hz
  obtain ⟨hh,h₁⟩ := narrowed s hC hβ hw hr hz
  obtain ⟨h₂,h₃⟩ := v.transverse hc (v.near hc h₁) h₁
  have ho : 0 < |ordinate g r z| := by linarith only [hw,hh,h₂]
  refine ⟨ho,by linarith only [hh,h₂],?_⟩
  unfold aperture
  linarith only [h₃,mul_le_mul_of_nonneg_left h₂ (mul_pos hC hβ).le,mul_pos (mul_pos hC hβ) ho]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
