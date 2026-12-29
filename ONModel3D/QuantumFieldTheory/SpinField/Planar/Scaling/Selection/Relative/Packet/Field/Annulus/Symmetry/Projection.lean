module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Fixed

/-! Project onto the fixed part of a stable spectral subspace
by applying its orthogonal projection and then averaging. -/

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

variable {U : Submodule ℝ (space Q Δ)}

def Stable (U : Submodule ℝ (space Q Δ)) : Prop :=
  ∀ g : Group3, ∀ v ∈ U, action s ho g v ∈ U

theorem average_stable (h : Stable s ho U) {v : space Q Δ} (hv : v ∈ U) :
    average s ho v ∈ U := by
  rw [average_apply]
  exact U.smul_mem _ (U.sum_mem fun g _ => h g v hv)

variable [U.HasOrthogonalProjection]

theorem project_action (h : Stable s ho U) (g : Group3) (v : space Q Δ) :
    action s ho g (U.starProjection v) = U.starProjection (action s ho g v) := by
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (h g _ (U.starProjection_apply_mem v))
  intro w hw
  rw [← map_sub,LinearIsometryEquiv.inner_map_eq_flip]
  exact Submodule.starProjection_inner_eq_zero v _ (h g⁻¹ _ hw)

theorem project_average (h : Stable s ho U) (v : space Q Δ) :
    average s ho (U.starProjection v) = U.starProjection (average s ho v) := by
  simp only [average_apply,map_smul,map_sum,project_action s ho h]

theorem project_inf [Submodule.HasOrthogonalProjection (U ⊓ fixed s ho)]
    (h : Stable s ho U) (v : space Q Δ) :
    (U ⊓ fixed s ho).starProjection v = average s ho (U.starProjection v) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := U ⊓ fixed s ho)
    ⟨average_stable s ho h (U.starProjection_apply_mem v),average_mem s ho _⟩ ?_
  intro w hw
  rw [inner_sub_left,inner_average s ho _ hw.2,← inner_sub_left]
  exact Submodule.starProjection_inner_eq_zero v _ hw.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry
end
