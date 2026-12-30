module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Column
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Sequences of moving walls on which all fixed displacements approach
one cluster law. Moving to the next wall preserves this property. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Filter MeasureTheory Critical Stress NonGaussian
open Equator.Rigid (normalizedLaw axialUnit axialUnit_limit Growth Measured)
open Selection.Network.Eliminate (sampleMesh)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Recursion.Hop (evenHop)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

/-- At each sample n, start at the level a n of the grid r n. -/
structure WallSequence (ν : ProbabilityMeasure Ω) (S : LatticeFamily) (p : RealTest)
    (Q : FieldLaw 2) (R : Spacing) (m : ℕ) (r : ℕ → ℕ → ℕ) (a : ℕ → ℕ) : Prop where
  steps : ∀ n, Steps m (17*width m) (r n) (r n) (fun l => m*r n l)
  large : Tendsto (fun n => r n (a n)) atTop atTop
  limit : ∀ l, Tendsto (fun n => law ν S (probeUnit ν S p) (sampleMesh R (r n (a n+l)))) atTop (𝓝 Q)

namespace WallSequence

variable {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ : ℝ} {p : RealTest} {S : LatticeFamily}
    {m : ℕ} {R : Spacing} {r : ℕ → ℕ → ℕ} {a : ℕ → ℕ}
    (h : WallSequence ν S p Q R m r a)

theorem right (h : WallSequence ν S p Q R m r a) :
    WallSequence ν S p Q R m r (fun n => a n+1) := by
  refine ⟨h.steps,tendsto_atTop_mono (fun n => ?_) h.large,fun l => (h.limit (l+1)).congr fun n => ?_⟩
  · rw [(h.steps n).scale]
    exact Nat.le_mul_of_pos_left _ (width_pos m)
  · rw [show a n+1+l = a n+(l+1) by omega]

theorem tail (h : WallSequence ν S p Q R m r a) (l : ℕ) :
    WallSequence ν S p Q R m r (fun n => a n+l) := by
  induction l with
  | zero => exact h
  | succ l ih => exact ih.right

include h in
theorem axial (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) :
    Tendsto (fun n => law ν S (axialUnit hν) (sampleMesh R (r n (a n)))) atTop (𝓝 (normalizedLaw Q)) := by
  obtain ⟨_,hu⟩ := Growth.of_twist hν Current.bounded_twist
  exact (axialUnit_limit hν hS hp ((Selection.Network.Eliminate.vanishing R).comp h.large)
    (h.limit 0) (hu.unit hν hS hp hQ)).1

include h in
theorem step {hν : IsFreeBoundaryState betaChi ν} (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) {s : Radial.System Q Δ} (hj : Joint Q)
    (ho : Interaction.OrthogonalLaw (normalizedLaw Q)) (hm : 8 ≤ width m)
    {X : ℕ → Ω → ℝ} {z : space Q Δ}
    (ht : Tracks hν S s R (fun n => r n (a n)) X z) (he : ∀ n, X n ∈ Even ν) :
    Tracks hν S s R (fun n => r n (a n+1))
      (fun n => fromWall (r n (a n+1)) (gather (r n (a n)) m (X n))) (evenHop s hj ho hm z) := by
  have hs (n) := (h.steps n).scale (a n)
  have hl := h.limit 1
  simp only [hs] at hl ⊢
  exact ht.even_step hS hp hw hQ hj h.large (fun n => (h.steps n).positive _) hm hl ho he

end WallSequence

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
