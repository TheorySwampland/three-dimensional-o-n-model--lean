module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Sandwich
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Polar
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Positivity

/-! Relative entropy of the actual swept tube. Conjugation by the
rotation of the first centre compares its reading with the clipped
profile readings on a single common disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Latitude

open Filter Metric Real Set
open Loop (patch)
open UniqueCFT.Entropy.Sweep (magnify)
open UniqueCFT.Entropy.Sweep.ArcLoop (orbit_re orbit_im orbit_norm)
open scoped Topology ComplexConjugate Pointwise

variable {θ r s t h ε : ℝ} {z w : ℂ}

open Corner.Shape (angle radius)
open UniqueCFT.Entropy.Sweep (direction norm_mul_direction)

variable {q : ℝ}

open Corner (Rotations Polar)
open Corner.Shape (value reading_fixed)
open Corner.Mix (reading reading_mono)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_monotone)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {ξ : ℝ → H} {T c : ℝ} {η : ℝ → ℝ}

def tubeCost (G : Ground H) (x : H) (θ r h : ℝ) : ℝ :=
  Corner.Mix.reading (planeNet G.net (tube θ r h)) x G.vacuum

theorem bounded_center (ht : θ ∈ belt) (r h c : ℝ) :
    Bornology.IsBounded (center (axis θ) '' piece θ r h c) := by
  have hi : ContinuousOn (center (axis θ)) (closedBall 0 (radius 1)) := by
    intro z hz
    have he := center_regular ht (mem_closedBall_zero_iff.mp hz)
    refine ContinuousAt.continuousWithinAt ?_
    unfold center
    refine ContinuousAt.div (by fun_prop) (by fun_prop) he
  exact ((isCompact_closedBall _ _).image_of_continuousOn hi).isBounded.subset
    (image_mono (subset_closure.trans (piece_closure _ _ _ _)))

theorem bounded_tube (θ r h : ℝ) : Bornology.IsBounded (tube θ r h) :=
  (UniqueCFT.Entropy.Sweep.ArcLoop.window 1 (Physical.thickness (Loop.Ratio.radius (θ,r))) 0 h).bounded.smul₀
    (Level.orbit (θ,r))

theorem polar_mono (p : Polar G x) {A B : Set ℂ} (hb : Bornology.IsBounded B)
    (h : A ⊆ B) :
    Corner.Mix.reading (planeNet G.net A) x G.vacuum ≤ Corner.Mix.reading (planeNet G.net B) x G.vacuum := by
  obtain ⟨K,hK⟩ := isBounded_iff_forall_norm_le.mp hb
  have hl : B ⊆ ball (0:ℂ) (|K|+1) := fun z hz =>
    mem_ball_zero_iff.mpr ((hK z hz).trans_lt ((le_abs_self K).trans_lt (lt_add_one _)))
  exact reading_mono ((p.finite _ (by positivity)).mono p.vacuum (planeNet_monotone _ hl))
    p.vacuum (planeNet_monotone _ h)

theorem tubeCost_mono (p : Polar G x) (ht : θ ∈ belt) (h : ℝ) :
    MonotoneOn (fun r => tubeCost G x θ r h) widths :=
  fun _ hr _ hs h' => polar_mono p (bounded_tube θ _ h) (tube_mono ht hr hs h')

theorem center_cost (hg : Rotations G ξ) (ht : θ ∈ belt) (T r h c : ℝ) :
    Corner.Mix.reading (planeNet G.net (center (axis θ) '' piece θ r h c)) (ξ T) G.vacuum =
      Corner.Shape.value G (ξ T) (1/4) 1 r (h • (bump θ + ContinuousMap.const Circle c)) := by
  obtain ⟨U,hU,hξ,hA⟩ := Corner.Angular.spin_action hg (axis θ) 2
  rw [← center_eq] at hA
  have he := hA _ (local_room.open_region _ _) (local_room.bounded_region _ _)
    (bounded_center ht r h c) (fun z hz => denom_regular ht
      (mem_closedBall_zero_iff.mp (piece_closure _ _ _ _ hz)))
  rw [piece,← he,reading_fixed U (hξ T) hU]
  rfl

theorem Short.compare (l : Short ε h) (p : Polar G (ξ T)) (hg : Rotations G ξ)
    (ht : θ ∈ belt) (hr : r ∈ widths) :
    Corner.Shape.value G (ξ T) (1/4) 1 r (h • (bump θ + ContinuousMap.const Circle (-ε))) ≤
        tubeCost G (ξ T) θ r h ∧
      tubeCost G (ξ T) θ r h ≤
        Corner.Shape.value G (ξ T) (1/4) 1 r (h • (bump θ + ContinuousMap.const Circle ε)) := by
  rw [← center_cost hg ht,← center_cost hg ht]
  exact ⟨polar_mono p (bounded_tube θ _ _) (l.inner ht hr),
    polar_mono p (bounded_center ht _ _ _) (l.outer ht hr)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Latitude
