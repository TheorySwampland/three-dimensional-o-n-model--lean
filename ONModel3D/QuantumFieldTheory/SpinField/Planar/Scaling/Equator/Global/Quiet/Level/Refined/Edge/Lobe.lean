module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Definition
import Mathlib.Tactic.Linarith

/-! The clipped pair can change only in the two lobes with clearance at both contacts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Metric Set Corner.Thin Bow.Fan

variable {c p q x : ℂ} {X Y : Set ℂ} {ρ C h : ℝ}

def lobe (c p q : ℂ) (ρ C h : ℝ) :=
  {x | |dist x c-ρ| ≤ C*h*reach p q x ∧ h ≤ reach p q x}

variable {a b : ℝ} (ha : h ≤ a) (hb : h ≤ b)

local notation "R" => ball c ρ
local notation "U" => clip R p q a b X
local notation "V" => clip R p q a b Y
local notation "L" => lobe c p q ρ C h

variable (d : Rim C h c p q ρ X Y)

include ha hb in
private theorem away (hx : x ∈ U \ V) : h ≤ reach p q x := by
  by_contra h₀
  have hn := lt_of_not_ge h₀
  exact hx.2 ((clip_inside ha hb hn).mpr ((clip_inside ha hb hn).mp hx.1))

include ha hb d in
private theorem changes_on_lobe (hx : x ∈ U \ R ∨ x ∈ R \ (U ∩ V)) :
    x ∈ L := by
  rcases hx with hx|hx
  · obtain ⟨h₁,h₂|h₂⟩ := clip_gap ha hb (.inl hx)
    · refine ⟨?_,h₁⟩
      rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hx.2))]
      exact d.high x (.inl h₂.1)
    · exact (hx.2 h₂.1).elim
  have hu : h ≤ reach p q x ∧ x ∉ X ∩ Y := by
    by_cases hX : x ∈ U
    · obtain ⟨h₁,h₂|h₂⟩ := clip_gap ha hb (.inr (show x ∈ R \ V from ⟨hx.1,fun h => hx.2 ⟨hX,h⟩⟩))
      · exact (h₂.2 hx.1).elim
      · exact ⟨h₁,fun h => h₂.2 h.2⟩
    obtain ⟨h₁,h₂|h₂⟩ := clip_gap ha hb (.inr (show x ∈ R \ U from ⟨hx.1,hX⟩))
    · exact (h₂.2 hx.1).elim
    · exact ⟨h₁,fun h => h₂.2 h.1⟩
  refine ⟨?_,hu.1⟩
  rw [abs_of_nonpos (sub_nonpos.mpr (mem_ball.mp hx.1).le),neg_sub]
  exact d.low x hu.2

include ha hb d in
theorem trimmed (hX : IsOpen X) (hY : IsOpen Y) :
    Changes R (L ∩ side c p q) (L \ side c p q) (U ∩ V) U (V \ closure U) := by
  have ho : IsOpen U := clip_open isOpen_ball hX
  have hv : IsOpen V := clip_open isOpen_ball hY
  have hg {z : ℂ} (hz : z ∈ L) : z ∈ (L ∩ side c p q) ∪ (L \ side c p q) :=
    (em (z ∈ side c p q)).imp (fun he => ⟨hz,he⟩) (fun he => ⟨hz,he⟩)
  refine ⟨ho.inter hv,ho,hv.sdiff isClosed_closure,inter_subset_left,
    disjoint_left.mpr (fun _ hz hy => hy.2 (subset_closure hz)),?_,?_,?_,?_⟩
  · exact fun _ hz => hg (changes_on_lobe ha hb d (.inr hz))
  · exact fun _ hz => hg (changes_on_lobe ha hb d (.inl hz))
  · intro z hz
    have he : z ∈ U \ V := ⟨hz.1,fun h => hz.2 ⟨hz.1,h⟩⟩
    have hh := clip_sdiff he
    refine ⟨⟨abs_le.mpr ⟨?_,d.high z (.inl hh.1)⟩,away ha hb he⟩,d.first hh⟩
    linarith only [d.low z (fun h => hh.2 h.2)]
  intro z hz
  have he : z ∈ V \ U := ⟨hz.1,fun h => hz.2 (subset_closure h)⟩
  have hh := clip_sdiff he
  refine ⟨⟨abs_le.mpr ⟨?_,d.high z (.inr hh.1)⟩,away ha hb he⟩,d.second hh⟩
  linarith only [d.low z (fun h => hh.2 h.1)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
