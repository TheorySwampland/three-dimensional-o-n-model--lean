module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Cap
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Lattice.Mirror

/-! A mesh smaller than the distance to the plane keeps an exterior
word separated from its reflected copy. No spacing between labels of
the same sign is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

open Cloud (Pos InSet)
open Collision.Ring (Wall)
open NonGaussian.Harmonic.Spatial (point unit)
open Replica.Free (Dose mirrorDose mirrorDose_apply)

variable {w : Wall} {n : ℕ} {δ : ℝ} {P N : List Dose} {i j : Site}

theorem reflected_pos (i : Fin 3) (k : ℤ) (hp : Pos P) : Pos (P.map (mirrorDose i k)) := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  exact Descent.mirror_nonneg i k (hp u hu)

private theorem flip_mem {v : Dose} (hi : i ∈ (mirrorDose w.axis (w.height n) v).support) :
    w.flip n i ∈ v.support := by
  rw [Finsupp.mem_support_iff, mirrorDose_apply] at hi
  exact Finsupp.mem_support_iff.mpr hi

private theorem across (ht : unit n ≤ δ) (hi : δ ≤ w.gap (point n (w.flip n i)))
    (hj : δ ≤ w.gap (point n j)) : δ ≤ dist (point n i) (point n j) := by
  have hd := w.dist_cross n (w.flip n i) j
  rw [w.flip_flip] at hd
  exact le_trans (by linarith only [hi, hj, ht]) hd

theorem reflected_distance (ht : unit n ≤ δ)
    (hw : ∀ u ∈ P ++ N, ∀ i ∈ u.support, δ ≤ w.gap (point n i))
    (hs : ∀ u ∈ P, ∀ v ∈ N, ∀ i ∈ u.support, ∀ j ∈ v.support,
      δ ≤ dist (point n i) (point n j)) :
    ∀ u ∈ N.map (mirrorDose w.axis (w.height n)) ++ P,
      ∀ v ∈ P.map (mirrorDose w.axis (w.height n)) ++ N,
        ∀ i ∈ u.support, ∀ j ∈ v.support, δ ≤ dist (point n i) (point n j) := by
  obtain ⟨hp, hn⟩ := List.forall_mem_append.mp hw
  intro u hu v hv i hi j hj
  rcases List.mem_append.mp hu with hmu | hu
  · obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hmu
    rcases List.mem_append.mp hv with hmv | hv
    · obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hmv
      rw [dist_comm, ← w.dist_flip n j i]
      exact hs v hv' u hu' _ (flip_mem hj) _ (flip_mem hi)
    exact across ht (hn u hu' _ (flip_mem hi)) (hn v hv _ hj)
  rcases List.mem_append.mp hv with hmv | hv
  · obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hmv
    rw [dist_comm]
    exact across ht (hp v hv' _ (flip_mem hj)) (hp u hu _ hi)
  exact hs u hu v hv i hi j hj

theorem exterior_side (ht : unit n ≤ δ)
    (hw : ∀ u ∈ P, ∀ i ∈ u.support, δ ≤ w.gap (point n i)) :
    InSet (Ring.side w.axis (w.height n) w.above) P :=
  fun u hu _ hi => w.mem_side (ht.trans (hw u hu _ hi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
