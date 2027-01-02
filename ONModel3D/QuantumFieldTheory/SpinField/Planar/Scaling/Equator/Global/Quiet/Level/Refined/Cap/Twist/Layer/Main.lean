module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Layer.Shape
import Mathlib.Tactic.Linarith

/-! Use exactly the auxiliary radii chosen by a simultaneous
pair in the original chart and the window chart. Only the two
inner disk identities need a new choice of aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Layer

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H}
    {P Q R B : VonNeumannAlgebra H} {I E O T V : Set ℂ}
    {c : ℂ} {s r i o : ℝ}

open Cell (InteriorExact ExteriorExact Resolves index algebra tile)
open UniqueCFT.Entropy.PulseWord.Algebra (join_le join_mono)

variable {A : Set ℂ} {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}

variable {κ δ : ℝ}
open scoped Pointwise

local notation "W" => planeNet G.net

theorem main (m : Seamless W) (h : Pair W κ 0 r δ i o) (hr : 0 < s)
    (hs : s ≤ Cell.chartRadius κ) (ho : o ≤ s)
    (hi : InteriorExact W (ball 0 s) (ball 0 i))
    (he : Exact.Both W (ball 0 s) (ball 0 r)) :
    Shape W (ball 0 s) (ball 0 i) (ball 0 r) (ball 0 o) := by
  have truncate {E : Set ℂ} (hv : E ⊆ ball 0 o)
      (ha : ExteriorExact W (ball 0 (Cell.chartRadius κ)) E) :=
    cut m isOpen_ball (Cell.disk m 0 hr) isOpen_ball
      (ball_subset_ball hs) (hv.trans (ball_subset_ball ho)) ha
  exact ⟨ball_subset_ball h.cuts.lower.le,ball_subset_ball h.cuts.upper.le,ball_subset_ball ho,
    hi,he,truncate Subset.rfl h.cuts.hull,h.cuts.ring,truncate sdiff_subset h.cuts.outer_ring,
    truncate sdiff_subset h.cuts.belt⟩

theorem placed (h : Pair (Level.placed M 1) κ c r δ i o) : Pair M κ c r δ i o := by
  have hm : Level.placed M 1 = M := by
    funext E
    change M ((1:ℝ) • E) = M E
    rw [one_smul]
  rwa [hm] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Layer
end
