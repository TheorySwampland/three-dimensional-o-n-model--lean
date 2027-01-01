module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Piece.Part
import Mathlib.Tactic.Linarith

/-! A separated planar charge before localization. The observer
may be long. Subdivision adds the two bounding circles of the
current layer, independently of the number of earlier layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Packet

open Set Metric
open Refined.Piece (charge Edge edge)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {s w t a r R : ℝ} {p c z y : ℂ} {N S T : Set ℂ}
    {K L : Finset (ℂ × ℝ)} {i j : ℂ × ℝ} {m n : ℕ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}

structure Shape (K : Finset (ℂ × ℝ)) (s : ℝ) (N S T : Set ℂ) : Prop where
  base : IsOpen N
  first : IsOpen S
  last : IsOpen T
  bound₀ : Bornology.IsBounded N
  bound₁ : Bornology.IsBounded S
  bound₂ : Bornology.IsBounded T
  disjoint₁ : Disjoint N S
  disjoint₂ : Disjoint N T
  edge₀ : Edge K N
  edge₁ : Edge K S
  far : ∀ z ∈ S, ∀ w ∈ T, 3*s/8 ≤ dist z w

def layer (c : ℂ) (a r : ℝ) := ball c r \ closure (ball c a)

def base (N S : Set ℂ) (c : ℂ) (a : ℝ) := N ∪ (S ∩ ball c a)

namespace Shape

variable (h : Shape K s N S T)
include h

theorem disjoint (hs : 0 < s) : Disjoint S T := by
  refine disjoint_left.mpr fun z hz ht => ?_
  have hh := h.far z hz z ht
  rw [dist_self] at hh
  linarith only [hh,hs]

theorem mono (hl : K ⊆ L) : Shape L s N S T :=
  {h with edge₀ := h.edge₀.mono hl, edge₁ := h.edge₁.mono hl}

theorem cut (hi : (c,r) ∈ K) : Shape K s N (S ∩ ball c r) T :=
  ⟨h.base,h.first.inter isOpen_ball,h.last,h.bound₀,h.bound₁.subset inter_subset_left,
    h.bound₂,h.disjoint₁.mono_right inter_subset_left,h.disjoint₂,h.edge₀,
    h.edge₁.inter (edge hi),fun _ hz => h.far _ hz.1⟩

theorem next (hs : 0 < s) (hi : (c,a) ∈ K) (hj : (c,r) ∈ K) :
    Shape K s (Packet.base N S c a) (S ∩ layer c a r) T := by
  have ha := h.cut hi
  refine ⟨h.base.union ha.first,h.first.inter (isOpen_ball.sdiff isClosed_closure),h.last,
    h.bound₀.union ha.bound₁,h.bound₁.subset inter_subset_left,h.bound₂,
    disjoint_union_left.mpr ⟨h.disjoint₁.mono_right inter_subset_left,?_⟩,
    disjoint_union_left.mpr ⟨h.disjoint₂,ha.disjoint hs⟩,h.edge₀.union ha.edge₁,
    h.edge₁.inter ((edge hj).inter (edge hi).outside),fun _ hz => h.far _ hz.1⟩
  exact disjoint_left.mpr fun _ hz ht => ht.2.2 (subset_closure hz.2)

theorem row (p : ℂ) (hp : ∀ z ∈ S, dist z p ≤ 40*s) : Piece.Row K p s N S T :=
  ⟨h.base,h.first,h.last,h.bound₀,h.bound₁,h.bound₂,h.disjoint₁,h.disjoint₂,
    h.edge₀,h.edge₁,hp,h.far⟩

end Shape

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Packet
end
