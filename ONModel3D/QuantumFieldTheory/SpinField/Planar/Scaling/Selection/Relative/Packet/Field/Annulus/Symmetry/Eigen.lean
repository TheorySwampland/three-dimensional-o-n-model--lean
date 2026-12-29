module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Band

/-! The common eigenspace of the radial dilations at one
exact energy and its invariant part. No choice of a reference
time or spectral basis enters their projections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry

open Critical MeasureTheory Filter Stress
open QFTInfra.Foundation (Point Config)
open Recovery.Letter.Restart.Symmetry (Signed Group3 spin_component)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace Topology Classical

variable {Q : FieldLaw 2} {Δ : ℝ}

open Stress.Insertion.Radial (Band UnitRadius flow Eigen)
variable (s : Field.Radial.System Q Δ) (ho : Interaction.OrthogonalLaw (normalizedLaw Q))

def eigen (Q : FieldLaw 2) (Δ p : ℝ) : Submodule ℝ (space Q Δ) where
  carrier := {v | Eigen (magneticExtension (normalizedKernel Q)) Δ p v}
  zero_mem' _ _ := by rw [map_zero,smul_zero]
  add_mem' ha hb t ht := by rw [map_add,ha t ht,hb t ht,smul_add]
  smul_mem' c a ha t ht := by rw [map_smul,ha t ht,smul_comm]

theorem mem_eigen {p : ℝ} {v : space Q Δ} :
    v ∈ eigen Q Δ p ↔ Eigen (magneticExtension (normalizedKernel Q)) Δ p v := Iff.rfl

theorem eigen_le_band (p : ℝ) :
    eigen Q Δ p ≤ Band (magneticExtension (normalizedKernel Q)) Δ p :=
  fun _ hv => (mem_eigen.mp hv).band

include s in
theorem eigen_finite (p : ℝ) : FiniteDimensional ℝ (eigen Q Δ p) := by
  have := s.finite p
  exact Submodule.finiteDimensional_of_le (eigen_le_band p)

abbrev fixedEigen (p : ℝ) : Submodule ℝ (space Q Δ) :=
  eigen Q Δ p ⊓ fixed s ho

theorem fixedEigen_finite (p : ℝ) : FiniteDimensional ℝ (fixedEigen s ho p) := by
  have := eigen_finite s p
  exact Submodule.finiteDimensional_of_le (S₂ := eigen Q Δ p) inf_le_left

theorem action_eigen (p : ℝ) : Stable s ho (eigen Q Δ p) := by
  intro g v hv t ht
  rw [← action_flow s ho ht,(mem_eigen.mp hv) t ht,map_smul]

theorem action_eigen_starProjection (p : ℝ) (g : Group3) (v : space Q Δ) :
    let _ := eigen_finite s p
    let U := eigen Q Δ p
    action s ho g (U.starProjection v) = U.starProjection (action s ho g v) := by
  intro _ _
  exact project_action s ho (action_eigen s ho p) g v

theorem average_eigen_starProjection (p : ℝ) (v : space Q Δ) :
    let _ := eigen_finite s p
    average s ho ((eigen Q Δ p).starProjection v) =
      (eigen Q Δ p).starProjection (average s ho v) := by
  intro _
  simpa only [average_apply] using project_average s ho (action_eigen s ho p) v

theorem fixedEigen_starProjection (p : ℝ) (v : space Q Δ) :
    let _ := eigen_finite s p
    let _ := fixedEigen_finite s ho p
    (fixedEigen s ho p).starProjection v =
      average s ho ((eigen Q Δ p).starProjection v) := by
  intro _ _
  simpa only [average_apply] using project_inf s ho (action_eigen s ho p) v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry
end
