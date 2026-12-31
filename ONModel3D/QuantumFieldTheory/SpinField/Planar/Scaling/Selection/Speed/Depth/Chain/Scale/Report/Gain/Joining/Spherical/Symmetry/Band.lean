module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Symmetry.Fixed

/-! The fixed space and the radial cut have commuting projections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Symmetry

open Filter
open Recovery.Letter.Restart.Symmetry (Signed Group3 spin_component)
open Letter.Packet.Field.Annulus.Symmetry (Internal factor)
open scoped Topology Classical
open Stress.Insertion.Radial (Band UnitRadius flow Eigen)

variable (s : Data Q K Δ) (ho : Interaction.OrthogonalLaw Q)


variable {U : Submodule ℝ (Hall K Δ)}

def Stable (U : Submodule ℝ (Hall K Δ)) : Prop :=
  ∀ g : Group3, ∀ v ∈ U, action s ho g v ∈ U

theorem average_stable (h : Stable s ho U) {v : Hall K Δ} (hv : v ∈ U) :
    average s ho v ∈ U := by
  rw [average_apply]
  exact U.smul_mem _ (U.sum_mem fun g _ => h g v hv)

variable [U.HasOrthogonalProjection]

theorem project_action (h : Stable s ho U) (g : Group3) (v : Hall K Δ) :
    action s ho g (U.starProjection v) = U.starProjection (action s ho g v) := by
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (h g _ (U.starProjection_apply_mem v))
  intro w hw
  rw [← map_sub,LinearIsometryEquiv.inner_map_eq_flip]
  exact Submodule.starProjection_inner_eq_zero v _ (h g⁻¹ _ hw)

theorem project_average (h : Stable s ho U) (v : Hall K Δ) :
    average s ho (U.starProjection v) = U.starProjection (average s ho v) := by
  simp only [average_apply,map_smul,map_sum,project_action s ho h]

theorem project_inf [Submodule.HasOrthogonalProjection (U ⊓ fixed s ho)]
    (h : Stable s ho U) (v : Hall K Δ) :
    (U ⊓ fixed s ho).starProjection v = average s ho (U.starProjection v) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := U ⊓ fixed s ho)
    ⟨average_stable s ho h (U.starProjection_apply_mem v),average_mem s ho _⟩ ?_
  intro w hw
  rw [inner_sub_left,inner_average s ho _ hw.2,← inner_sub_left]
  exact Submodule.starProjection_inner_eq_zero v _ hw.1

theorem action_band (p : ℝ) :
    Stable s ho (Band (magneticExtension K) Δ p) := by
  rintro g _ ⟨u,hu,rfl⟩
  obtain ⟨C,hC⟩ := hu.bound
  refine ⟨fun t => action s ho g (u t),⟨?_,C,?_⟩,rfl⟩
  · intro a b ha hb
    rw [← action_flow s ho ha,hu.agrees _ _ ha hb]
  intro t ht
  rw [LinearIsometryEquiv.norm_map]
  exact hC t ht

theorem action_starProjection (p : ℝ) [FiniteDimensional ℝ (Band (magneticExtension K) Δ p)]
    (g : Group3) (v : Hall K Δ) :
    action s ho g ((Band (magneticExtension K) Δ p).starProjection v) =
      (Band (magneticExtension K) Δ p).starProjection (action s ho g v) :=
  project_action s ho (action_band s ho p) g v

end Symmetry

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
