module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Projection

/-! Signed permutations preserve the growth of every backward
orbit. Taking the fixed part commutes with the radial band cutoff. -/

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

abbrev sector (p : ℝ) : Submodule ℝ (space Q Δ) :=
  Band (magneticExtension (normalizedKernel Q)) Δ p ⊓ fixed s ho

theorem sector_finite (p : ℝ) : FiniteDimensional ℝ (sector s ho p) := by
  have := s.finite p
  exact Submodule.finiteDimensional_of_le
    (S₂ := Band (magneticExtension (normalizedKernel Q)) Δ p) inf_le_left

theorem action_band (p : ℝ) :
    Stable s ho (Band (magneticExtension (normalizedKernel Q)) Δ p) := by
  rintro g _ ⟨u,hu,rfl⟩
  obtain ⟨C,hC⟩ := hu.bound
  refine ⟨fun t => action s ho g (u t),⟨?_,C,?_⟩,rfl⟩
  · intro a b ha hb
    rw [← action_flow s ho ha,hu.agrees _ _ ha hb]
  intro t ht
  rw [LinearIsometryEquiv.norm_map]
  exact hC t ht

theorem action_starProjection (p : ℝ) (g : Group3) (v : space Q Δ) :
    let _ := s.finite p
    let U := Band (magneticExtension (normalizedKernel Q)) Δ p
    action s ho g (U.starProjection v) = U.starProjection (action s ho g v) := by
  intro _ _
  exact project_action s ho (action_band s ho p) g v

theorem average_starProjection (p : ℝ) (v : space Q Δ) :
    let _ := s.finite p
    average s ho ((Band (magneticExtension (normalizedKernel Q)) Δ p).starProjection v) =
      (Band (magneticExtension (normalizedKernel Q)) Δ p).starProjection (average s ho v) := by
  intro _
  simpa only [average_apply] using project_average s ho (action_band s ho p) v

theorem sector_starProjection (p : ℝ) (v : space Q Δ) :
    let _ := s.finite p
    let _ := sector_finite s ho p
    (sector s ho p).starProjection v =
      average s ho ((Band (magneticExtension (normalizedKernel Q)) Δ p).starProjection v) := by
  intro _ _
  simpa only [average_apply] using project_inf s ho (action_band s ho p) v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry
end
