module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Table.Turn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The frontier of a partial sweep lies on the two boundary circles
of the full sweep and its two endpoint circles. This follows by
testing the partial sweep against one long sweep covering the ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A B E F : Set ℂ} {z : ℂ} {r : ℝ}
    {ι : Type*}

open Physical (Facing thickness arc hull core)
open UniqueCFT.Entropy.Sweep.ArcLoop (region rotated long₁ long₂ mono)
open UniqueCFT.Geometry (angleWidth angleWidth_pos)

variable {κ : ℝ}

theorem rim_union (w : Seamless M) (ha : Seam M (frontier A)) (hb : Seam M (frontier B)) :
    Seam M (frontier (A ∪ B)) :=
  (ha.union hb).mono w ((frontier_union_subset A B).trans
    (union_subset_union inter_subset_left inter_subset_right)) isClosed_frontier

theorem rim_inter (w : Seamless M) (ha : Seam M (frontier A)) (hb : Seam M (frontier B)) :
    Seam M (frontier (A ∩ B)) :=
  (ha.union hb).mono w ((frontier_inter_subset A B).trans
    (union_subset_union inter_subset_left inter_subset_right)) isClosed_frontier

theorem rim_outside (w : Seamless M) (ha : Seam M (frontier A)) (hb : Seam M (frontier B)) :
    Seam M (frontier (A \ closure B)) := by
  rw [sdiff_eq]
  refine rim_inter w ha ?_
  rw [frontier_compl]
  exact hb.mono w frontier_closure_subset isClosed_frontier

theorem rim_facing (w : Seamless M) (hf : Facing F A) (ho : IsOpen A)
    (hi : A ⊆ B) (hc : B ⊆ F) (hs : Seam M (frontier B)) : Seam M (frontier A) := by
  obtain ⟨p,q,s,hp,h⟩ := hf
  refine (hs.union ((circle w p hp).union (circle w q hp))).mono w ?_ isClosed_frontier
  intro z hz
  by_cases he : z ∈ B
  · exact .inr (h _ (hc he) hz.1 (by rw [← ho.interior_eq]; exact hz.2))
  exact .inl ⟨closure_mono hi hz.1,fun hn => he (interior_subset hn)⟩

theorem ring_cover (hκ : κ ∈ Ioo (1:ℝ) 2) :
    hull κ \ closure (core κ) ⊆ arc 0 (20 * angleWidth) κ := by
  rw [hull,core,closure_ball _ (Physical.core_pos hκ).ne',← (Physical.gap_one hκ).cover]
  have h := angleWidth_pos
  exact union_subset (mono le_rfl (by linarith only [h])) (mono (by linarith only [h]) le_rfl)

theorem arc_inside (a b κ : ℝ) : arc a b κ ⊆ hull κ \ closure (core κ) := by
  intro z hz
  obtain ⟨hl,hu⟩ := Price.Arc.radial_bounds one_pos hz
  exact ⟨mem_ball_zero_iff.mpr hu, fun hi =>
    hl.not_ge (mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hi))⟩

theorem rim_arc (w : Seamless M) (hκ : κ ∈ Ioo (1:ℝ) 2) (a b : ℝ) :
    Seam M (frontier (arc a b κ)) :=
  rim_facing w (Physical.facing (Physical.gap_one hκ) 0 (20*angleWidth) a b)
    ((Physical.arc_nested a b).opened hκ) (arc_inside ..) (ring_cover hκ)
    (rim_outside w (disk w 0 (Physical.hull_pos hκ)) (disk w 0 (Physical.core_pos hκ)))

theorem preimage_arc (s a b κ : ℝ) :
    rotation (Circle.exp s) ⁻¹' arc a b κ = arc (a-s) (b-s) κ := by
  ext z
  have h := rotated 1 (thickness κ) (a-s) (b-s) s z
  rw [show s+(a-s) = a by ring,show s+(b-s) = b by ring] at h
  exact h.symm

theorem rim_frame (w : Seamless M) (hκ : κ ∈ Ioo (1:ℝ) 2) (s a b : ℝ) :
    Seam M (frontier (rotation (Circle.exp s) ⁻¹' arc a b κ)) := by
  rw [preimage_arc]
  exact rim_arc w hκ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell
