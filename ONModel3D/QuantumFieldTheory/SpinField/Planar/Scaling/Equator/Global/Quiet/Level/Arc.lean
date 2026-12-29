module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Increment
import Mathlib.Tactic.Linarith

/-! Information of two overlapping circular arcs in a vector state that
is invariant under rotations about the common centre. Either end of the
pair can be split, and only the three angular lengths matter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Set Real
open Physical (arc arc_nested gap_one facing amount)
open UniqueCFT.Entropy.Sweep (PlanarMap)
open UniqueCFT.Entropy.Sweep.ArcLoop (overlap_union rotated)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (conjugate)
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ξ : H} {M : Set ℂ → VonNeumannAlgebra H} {F G : Set ℂ} {κ a a' b c e e' s : ℝ}

/-- Two arcs with the common part from b to c. -/
def span (ξ : H) (M : Set ℂ → VonNeumannAlgebra H) (κ a b c e : ℝ) : ℝ≥0∞ :=
  info ξ M (arc a c κ) (arc b e κ)

theorem crossed (hκ : κ ∈ Ioo (1:ℝ) 2) (a c b e : ℝ) : Crossed (arc a c κ) (arc b e κ) :=
  ⟨(arc_nested ..).opened hκ,((arc_nested ..).window hκ).bounded,(arc_nested ..).opened hκ,
    ((arc_nested ..).window hκ).bounded,facing (gap_one hκ) ..,facing (gap_one hκ) ..⟩

/-- Split the left end. -/
theorem span_left (v : Vacuum ξ) (hM : Seamless M) (hκ : κ ∈ Ioo (1:ℝ) 2)
    (h₁ : a ≤ a') (h₂ : a' ≤ b) (h₃ : b ≤ c) (h₄ : c ≤ e) (hs : e - a ≤ π + π/2) :
    span ξ M κ a b c e = span ξ M κ a' b c e + span ξ M κ a a' c e := by
  have hu : arc a' c κ ∪ arc b e κ = arc a' e κ := overlap_union _ _ h₂ h₃ h₄
  have hi : arc a c κ ∩ arc b e κ = arc b c κ := (gap_one hκ).inter (h₁.trans h₂) h₃ h₄ hs
  have h := info_chain v hM (crossed hκ a c b e) (crossed hκ a' c b e)
    (hu.symm ▸ crossed hκ a c a' e) (UniqueCFT.Entropy.Sweep.ArcLoop.mono h₁ le_rfl)
    (hi.le.trans (UniqueCFT.Entropy.Sweep.ArcLoop.mono h₂ le_rfl))
  rwa [hu] at h

/-- Split the right end. -/
theorem span_right (v : Vacuum ξ) (hM : Seamless M) (hκ : κ ∈ Ioo (1:ℝ) 2)
    (h₁ : a ≤ b) (h₂ : b ≤ c) (h₃ : c ≤ e') (h₄ : e' ≤ e) (hs : e - a ≤ π + π/2) :
    span ξ M κ a b c e = span ξ M κ a b c e' + span ξ M κ a b e' e := by
  have hu : arc b e' κ ∪ arc a c κ = arc a e' κ := by
    rw [union_comm]
    exact overlap_union _ _ h₁ h₂ h₃
  have hi : arc b e κ ∩ arc a c κ = arc b c κ := by
    rw [inter_comm]
    exact (gap_one hκ).inter h₁ h₂ (h₃.trans h₄) hs
  have h := info_chain v hM (crossed hκ b e a c) (crossed hκ b e' a c)
    (hu.symm ▸ crossed hκ b e a e') (UniqueCFT.Entropy.Sweep.ArcLoop.mono le_rfl h₄)
    (hi.le.trans (UniqueCFT.Entropy.Sweep.ArcLoop.mono le_rfl h₃))
  rw [hu] at h
  rw [span, info_symm v hM (crossed hκ ..), h, info_symm v hM (crossed hκ b e' a c),
    info_symm v hM (crossed hκ b e a e')]
  rfl

/-- A symmetry of the state and the net does not change the information. -/
theorem info_map {f : ℂ ≃ₜ ℂ} (h : PlanarMap ξ M M f) (hξ : ‖ξ‖ = 1) (hc : Crossed F G) :
    info ξ M (f ⁻¹' F) (f ⁻¹' G) = info ξ M F G := by
  obtain ⟨u,hu,hm⟩ := h
  have h₁ := hm _ (hc.first.inter hc.last) (hc.first_bounded.subset inter_subset_left)
  have h₂ := hm _ (hc.first.sdiff isClosed_closure)
    (hc.first_bounded.subset (sdiff_subset (t := closure G)))
  have h₃ := hm _ (hc.last.sdiff isClosed_closure)
    (hc.last_bounded.subset (sdiff_subset (t := closure F)))
  rw [info, amount, UniqueCFT.Entropy.Sweep.Curve.charge, ← f.preimage_closure,
    ← f.preimage_closure, ← preimage_inter, ← preimage_sdiff, ← preimage_sdiff, h₁, h₂, h₃,
    ← conjugate_join]
  have h := chargeAt_conjugate u hξ (M (F ∩ G)) (join (M (F ∩ G)) (M (F \ closure G)))
    (M (G \ closure F))
  rwa [hu] at h

/-- Invariance of the state and the net under rotations about the origin. -/
def Round (ξ : H) (M : Set ℂ → VonNeumannAlgebra H) : Prop :=
  ∀ a : Circle, PlanarMap ξ M M (rotation a)

theorem span_turn (h : Round ξ M) (hξ : ‖ξ‖ = 1) (hκ : κ ∈ Ioo (1:ℝ) 2) (s a b c e : ℝ) :
    span ξ M κ (s+a) (s+b) (s+c) (s+e) = span ξ M κ a b c e := by
  have hp (u w : ℝ) : (rotation (Circle.exp s)).toHomeomorph ⁻¹' arc (s+u) (s+w) κ = arc u w κ :=
    Set.ext fun z => (rotated _ _ u w s z).symm
  have hm := info_map (f := (rotation (Circle.exp s)).toHomeomorph) (h (Circle.exp s)) hξ
    (crossed hκ (s+a) (s+c) (s+b) (s+e))
  rw [hp, hp] at hm
  exact hm.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
