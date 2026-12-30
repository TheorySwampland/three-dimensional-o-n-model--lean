module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Change.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Assembly
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Range

/-! The open estimate for one change of net, for every pair of adjacent nets
at the scale of the mesh. The change of cutoff and the sum of the updates
without displacement are small on the first wall. For two dyadic steps on
one mesh this is the undisplaced estimate. For two meshes with equal net
fractions it compares the readings of two units of length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root

/-- The sum of all updates without displacement, together with the changes
of cutoff, is small already on the first wall. The two nets are adjacent,
and the coarse one has the fraction of index j on the given mesh. -/
def Settled (d : Design) (S : LatticeFamily) (K : Set (FieldLaw 2)) (H q γ : ℝ) : Prop :=
  ∀ᶠ j in atTop, ∀ Q ∈ K, ∀ (b : ℕ → Length.Band) (a z : ℕ → Spacing),
    Realization S b a z Q → ∀ᶠ k in atTop, ∀ (s : ℕ → ℝ) (n m : ℕ),
      Adjacent s n m → s n = fraction j → meshRadius (a k) ≤ n → n ≤ 2 * meshRadius (a k) →
      ∀ N : Nets, d.Link s n m N → ∀ c,
        Volume.prediction (b k) (d.turnover N (b k) s n m c +
          total (2*N.reach) (d.increment N (b k) c)) (d.breadth s m) ≤
          H * ((Mesh.length s m)⁻¹ ^ 3 * Mesh.depth d.A (s m)^q) * fraction j ^ (3+γ)

variable {d : Design} {S : LatticeFamily} {K : Set (FieldLaw 2)} {H q γ : ℝ}

theorem Settled.undisplaced (h : d.Settled S K H q γ) : d.Undisplaced S K H q γ := by
  filter_upwards [h] with j hj
  intro Q hQ b a z hr
  filter_upwards [hj Q hQ b a z hr,(meshRadius_tendsto hr.fine).eventually_ge_atTop j]
    with k hk hjk
  intro N hN c
  have ht := hk (schedule (a k)) (level (a k) j) (level (a k) (j+1)) (adjacent (a k) j)
    (schedule_at _ _) (Nat.le_add_right _ _) (by unfold level; omega) N hN.link c
  rw [length_at,turnover,schedule_at,schedule_at] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
end
