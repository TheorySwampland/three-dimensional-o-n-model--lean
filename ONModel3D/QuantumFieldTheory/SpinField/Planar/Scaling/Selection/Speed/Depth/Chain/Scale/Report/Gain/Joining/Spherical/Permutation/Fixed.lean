module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Symmetry.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Permutation.Action

/-! Average over the actual finite group and preserve the fixed vectors under the radial flow. -/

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

namespace Permutation

open Filter
open Recovery.Letter.Restart.Symmetry (Signed Group3 spin_component)
open Letter.Packet.Field.Annulus.Symmetry (Internal factor)
open scoped Topology Classical
open Stress.Insertion.Radial (Band UnitRadius flow Eigen)

variable (s : Data Q K Δ) (ho : SignedLaw Q)

def fixed : Submodule ℝ (Hall K Δ) where
  carrier := {v | ∀ g, action s ho g v = v}
  zero_mem' g := map_zero _
  add_mem' hu hv g := by rw [map_add,hu g,hv g]
  smul_mem' r v hv g := by rw [map_smul,hv g]

theorem mem_fixed {v : Hall K Δ} :
    v ∈ fixed s ho ↔ ∀ g, action s ho g v = v := Iff.rfl

def average : Hall K Δ →L[ℝ] Hall K Δ :=
  (Fintype.card Group3:ℝ)⁻¹ • ∑ g, (action s ho g).toContinuousLinearEquiv.toContinuousLinearMap

theorem average_apply (v : Hall K Δ) :
    average s ho v = (Fintype.card Group3:ℝ)⁻¹ • ∑ g, action s ho g v := by
  rw [average,smul_apply,sum_apply]
  rfl

theorem average_mem (v : Hall K Δ) : average s ho v ∈ fixed s ho := by
  intro g
  rw [average_apply,map_smul,map_sum]
  refine congrArg ((Fintype.card Group3:ℝ)⁻¹ • ·)
    (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun u => ?_)
  change _ = action s ho (g*u) v
  rw [map_mul]
  rfl

theorem inner_average (v : Hall K Δ) {w : Hall K Δ} (hw : w ∈ fixed s ho) :
    ⟪average s ho v,w⟫ = ⟪v,w⟫ := by
  have he (g : Group3) : ⟪action s ho g v,w⟫ = ⟪v,w⟫ := by
    have h := (action s ho g).inner_map_map v w
    rwa [(mem_fixed s ho).mp hw g] at h
  rw [average_apply,real_inner_smul_left,sum_inner]
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    inv_mul_cancel_left₀ (by positivity : (Fintype.card Group3:ℝ) ≠ 0)]

theorem flow_fixed {t : ℝ} (ht : UnitRadius t) {v : Hall K Δ} (hv : v ∈ fixed s ho) :
    flow (magneticExtension K) Δ t v ∈ fixed s ho := by
  intro g
  rw [action_flow s ho ht,(mem_fixed s ho).mp hv g]

end Permutation

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
