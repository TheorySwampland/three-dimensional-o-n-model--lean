module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Eigen

/-!
# Realizing a level by separated mirror pairs

The two representatives use the same sequence of spacings.
There is no need to choose them linearly on the lattice. The
limiting pairing alone is bilinear on the level.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Layer

open Grading

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {L : Submodule ℝ E}
    {H : ℝ → Form E} {C : ℝ} {k : ℕ}

structure Model (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ → ℕ)
    (L : Submodule ℝ E) (p : ℝ) (H : ℝ → Form E) where
  left : L → PointSource n
  right : L → PointSource n
  inner : ∀ x, (left x).Degree p
  outer : ∀ x, (right x).Degree p
  pair : ∀ u : ℝ, 0 < u → ∀ x y : L, Tendsto (fun k =>
    mixed ν ((left x).X k) ((right y).X k) 0 (twice ⌊u * n k⌋₊)) atTop (𝓝 (H (2*u) x y))

variable (P : Model ν n L p H)

theorem Model.null (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hh : Positive (H 1)) {x : L}
    (hx : (P.left x).Null) : (x : E) = 0 := by
  have hr : (0 : ℝ) < 1/2 := by norm_num
  have h := P.pair _ hr x x
  rw [show 2 * (1/2 : ℝ) = 1 by norm_num] at h
  have hz : Tendsto (fun j => position (mesh (n j)) (0 : Site)) atTop (𝓝 0) :=
    tendsto_pi_nhds.mp (PointSource.image_limit hn hr) 0
  exact hh.zero (tendsto_nhds_unique h (mixed_zero hν (wall_of_twist hν ht)
    hn hz (twice_limit hn hr) (PointSource.image_ne hr).symm hx (P.outer x)))

theorem Model.lower (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hh : Positive (H 1))
    (hv : LowerVacuum ν Q) (h4 : Fourth ν a) (ha : 2 < a)
    {x : L} (hi : (P.left x).Invisible ν Q) (hp : p ≤ 2) : (x : E) = 0 :=
  P.null hν ht hn hh (hi.null_of_le hn (P.inner x) hp hv h4 ha)

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
