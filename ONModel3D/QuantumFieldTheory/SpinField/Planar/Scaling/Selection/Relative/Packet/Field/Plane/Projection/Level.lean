module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Projection.Limit
import Mathlib.Tactic.Linarith

/-! An open band about a level set separates the two closed
pieces of its complement. If the four moving observations
converge, the decreasing bands give the common record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Projection

open Critical Filter MeasureTheory
open Equator.Rigid (normalizedLaw)
open NonGaussian (betaChi)
open Recovery.Strong.Magnetic (info)
open Recovery.Separation.Boundary (Markov ProjectionLimit)
open QFTInfra.Foundation (Point)

def upper (f : Point 2 → ℝ) (r : ℝ) := {x | r < f x}
def lower (f : Point 2 → ℝ) (r : ℝ) := {x | f x < r}
def strip (f : Point 2 → ℝ) (r d : ℝ) := upper f (r-d) ∩ lower f (r+d)
@[instance_reducible] def record (f : Point 2 → ℝ) (r : ℝ) (d : ℕ → ℝ) := ⨅ n, info (strip f r (d n))

variable {Q : FieldLaw 2} {Δ : ℝ} {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem level (s : Radial.System Q Δ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    {f : Point 2 → ℝ} (hf : Continuous f) (r : ℝ) {d : ℕ → ℝ}
    (hd : ∀ n, 0 < d n) (ha : Antitone d)
    (h₁ : ProjectionLimit (normalizedLaw Q).toMeasure
      (fun n => info (upper f (r+d n))) (info (upper f r)))
    (h₂ : ProjectionLimit (normalizedLaw Q).toMeasure
      (fun n => info (lower f (r-d n))) (info (lower f r)))
    (h₃ : ProjectionLimit (normalizedLaw Q).toMeasure
      (fun n => info (upper f (r-d n))) (info (upper f r)))
    (h₄ : ProjectionLimit (normalizedLaw Q).toMeasure
      (fun n => info (lower f (r+d n))) (info (lower f r))) :
    Markov (normalizedLaw Q).toMeasure (info (upper f r)) (info (lower f r))
      (record f r d) := by
  obtain ⟨⟨a,z,hu,hl⟩,hn⟩ := source s hν hS hp hQ
  refine Recovery.Separation.Boundary.limit (W := fun n => strip f r (d n))
    ?_ ?_ h₁ h₂ h₃ h₄ (fun _ => Set.inter_subset_left) (fun _ => Set.inter_subset_right)
  · exact fun _ _ hi _ hx => ⟨lt_of_le_of_lt (sub_le_sub_left (ha hi) r) hx.1,
      lt_of_lt_of_le hx.2 (add_le_add_right (ha hi) _)⟩
  intro n
  refine Recovery.Separation.of_closed hν hS hu hl hn (isClosed_le continuous_const hf)
    (isClosed_le hf continuous_const) ?_ ?_
    (fun x hx => (show r+d n < f x from hx).le)
    (fun x hx => (show f x < r-d n from hx).le)
  · refine Set.disjoint_left.mpr fun x hx hy => ?_
    exact (show r - d n < r + d n by linarith only [hd n]).not_ge (hx.trans hy)
  ext x
  change ¬ (r-d n < f x ∧ f x < r+d n) ↔ r+d n ≤ f x ∨ f x ≤ r-d n
  rw [not_and_or,not_lt,not_lt,or_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Projection
end
