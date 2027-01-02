module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Renew
import Mathlib.LinearAlgebra.Basis.Defs

/-! Separate a finite jet product into real observations of the two factors. This preserves all coordinates of the same dual matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Finset Network Network.Flow
open Network.Flow.Mark (Book Space)
open Network.Flow.Mark.Book (sphere)
open Network.Flow.Joint.Density.Annulus (crown)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ J ι : Type} [Fintype κ] [CommRing J] [Algebra ℝ J] [Fintype ι]
    {F G : Frame κ} {W : Flow.Family → ℝ} {Z : Flow.Family → J}
    {c C : ℝ} {η : Wide} {w : Flow.Family} {q : Flow.Sphere} {n : ℕ}

set_option maxHeartbeats 1000000

variable (μ : Module.Dual ℝ J)

def coordinates (e : Module.Basis ι ℝ J) (Z : Flow.Family → J)
    (l : ι) (x : Flow.Family) := e.repr (Z x) l

def channel (e : Module.Basis ι ℝ J) (l : ι) : Module.Dual ℝ J :=
  μ.comp (LinearMap.mulLeft ℝ (e l))

theorem coordinate_pair (e : Module.Basis ι ℝ J) (x : Flow.Family) (z : J) :
    μ (Z x * z) = ∑ l, coordinates e Z l x * channel μ e l z := by
  conv_lhs => rw [← e.sum_repr (Z x),sum_mul,map_sum]
  exact sum_congr rfl fun l _ => by rw [smul_mul_assoc,map_smul,smul_eq_mul]; rfl

variable {f : ι → Flow.Family → ℝ} {φ : ι → Module.Dual ℝ J}
    (hp : ∀ x z, μ (Z x * z) = ∑ l, f l x * φ l z)

include hp

omit [Fintype κ] in
theorem crown_read (i : κ) (z : J) :
    μ (crown F Z (w,q) n i * z) = ∑ l, crown F (f l) (w,q) n i * φ l z := by
  simp only [crown,sum_mul,map_sum,smul_mul_assoc,map_smul,smul_eq_mul,hp,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem component (D : Module.End J (κ → J)) (i : κ) (z : J) :
    μ (z * D (crown F Z (w,q) n) i) =
      ∑ k, ∑ l, crown F (f l) (w,q) n k * φ l (z * Book.entry D i k) := by
  rw [Book.apply_entry,mul_sum,map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_assoc,mul_comm (z * _),crown_read μ hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
