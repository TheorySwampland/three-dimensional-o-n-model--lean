module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.View
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Frame

/-! Filling the omitted disks recovers the whole conditioning
algebra by removal of finitely many circular seams. Each filling
is tested against a single circular side in its own frame. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Cut

open Set Metric Strong.Opening
open Refined.Cell (Seam)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {N A : Set ℂ} {c : ℂ} {d b s t : ℝ} {k : ℕ} {g : Chart N c d b k}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H}

theorem pool_open (N : Set ℂ) (c : ℂ) (d s : ℝ) : IsOpen (pool N c d s) :=
  (bed_open N c d s).union isClosed_closedBall.isOpen_compl

namespace View

variable (v : View g s t)

theorem frames (m : Seamless M) (ha : A ⊆ closedBall c (d/4)) :
    Frames M A (pool N c d s) v.window v.piece where
  opened _ := isOpen_ball
  rim i := Refined.Cell.disk m (v.mark i).point (mul_pos g.pos g.size)
  read _ := (pool_open _ _ _ _).inter isOpen_ball
  within := v.piece_sub
  remote := v.away ha
  apart _ j he := (v.spacing he).symm.mono_left ((v.piece_sub j).trans inter_subset_left)

theorem frame (x : H) (M : Set ℂ → VonNeumannAlgebra H) (i : ↥g.cross.points) :
    frameCharge x M v.rest (v.window i) (v.piece i) =
    frameCharge x M ((v.mark i).side \ v.cap i) (v.window i)
      ((v.mark i).side ∩ ball (v.mark i).point (6*t)) := by
  rw [frameCharge,frameCharge,v.rest_eq,v.piece_eq]

theorem displayed (m : Seamless (planeNet G.net)) :
    planeNet G.net (Frames.displayed v.rest v.piece Finset.univ) =
      planeNet G.net (pool N c d s) := by
  refine le_antisymm (m.planar.isotone (union_subset sdiff_subset
    (iUnion_subset fun _ => iUnion_subset fun _ => inter_subset_left))) ?_
  have he := Seam.family (D := fun i : ↥g.cross.points => sphere (v.mark i).point (6*t))
    (fun _ => Refined.Cell.circle m _ (mul_pos (by norm_num : (0:ℝ) < 6) v.pos))
  rw [he.unbounded m (pool_open N c d s)]
  refine m.planar.isotone ?_
  rintro x ⟨hx,hh⟩
  by_cases hc : x ∈ ⋃ i, v.cap i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hc
    refine Or.inr (mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,hx,mem_ball.mpr ?_⟩)
    exact (mem_closedBall.mp hi).lt_of_ne fun h =>
      hh (mem_iUnion.mpr ⟨i,mem_sphere.mpr h⟩)
  exact Or.inl ⟨hx,hc⟩

theorem apart (m : Seamless M) (i : ↥g.cross.points) :
    Apart (join (M (v.rest ∩ v.window i)) (M (v.window i)).commutant) (M (v.piece i)) :=
  (m.planar.locality ((v.omitted i).mono_left inter_subset_left)).join_left
    (anti (m.planar.isotone ((v.piece_sub i).trans inter_subset_left)))

end View

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Cut
