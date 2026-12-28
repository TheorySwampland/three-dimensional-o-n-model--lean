module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Sweep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Collision.Rotation

/-!
# The two rotation contacts in the spin-two channel

For the second divergence it is enough to test the elementary
skew generators. Symmetry of that contact is preserved under the
transfer to the standard stress. The first contact then annihilates
the traceless tensor of two-point pairings.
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

namespace Class

open Collision

variable {Y : PointSource n} {B b : ℝ}

structure Contact (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ B : ℝ) {n : ℕ → ℕ} (Y : PointSource n) (c : Part) (b : ℝ) where
  C : Coefficient
  D : Coefficient
  two : Tensor
  left : SymmetricTail C
  right : SymmetricTail D
  compatible : Collision.Compatible C D
  symmetric : two.IsSymm
  trace : two.trace = 0
  measured : b = contraction (polarization c) two
  direct : ∀ R : Tensor, R.transpose = -R → ∀ k l,
    rotation C R k l = (two * R - R * two) k l
  reverse : ∀ i j k l, ∃ S : Sweep ν z Δ B Y, rotation D (turn i j) k l = S.value

theorem Contact.zero (F : Contact ν z Δ B Y c b) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop) (hY : Y.Degree 3)
    (hv : LowerVacuum ν (magneticTests z)) (h4 : Fourth ν a) (ha : 2 < a) :
    b = 0 := by
  have hh : SymmetricHead F.D := by
    intro i j k l
    obtain ⟨G, hg⟩ := F.reverse j i k l
    rw [rotation_turn, G.zero hν hS h ht hn hY hv h4 ha, sub_eq_zero] at hg
    exact hg
  have hz := zero_of_contact F.compatible F.left F.right hh F.symmetric F.trace F.direct
  rw [F.measured, hz]
  simp [contraction]

end Class

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
