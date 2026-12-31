module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cut

/-! Use an arbitrary high cut to estimate an unrelated shorter time. The orthogonal complement is closed even before proving any finite-rank assertion. -/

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

namespace Heat

open Stress.Insertion.Radial (Band UnitRadius flow band_invariant band_estimate flow_contract)

theorem truncate (s : Data Q K Δ) {p t u : ℝ} (hp : 0 ≤ p)
    (ht : UnitRadius t) (hu : UnitRadius u) (x y : Hall K Δ) :
    |⟪flow (magneticExtension K) Δ t x,y⟫| ≤
      (t^p * ‖y‖ + u^(-p) * ‖flow (magneticExtension K) Δ u y‖) * ‖x‖ := by
  let V := Band (magneticExtension K) Δ p
  let T := flow (magneticExtension K) Δ t
  let C := u^(-p) * ‖flow (magneticExtension K) Δ u y‖
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg hu.1.le _) (norm_nonneg _)
  have hc : ∀ z ∈ V.topologicalClosure, |⟪T z,y⟫| ≤ C * ‖z‖ := by
    have hz : IsClosed {z | |⟪T z,y⟫| ≤ C * ‖z‖} := isClosed_le (by fun_prop) (by fun_prop)
    refine fun _ h => closure_minimal (s := (V : Set (Hall K Δ))) ?_ hz h
    intro z hz'
    refine (band_estimate s.conformal s.bounded
      (band_invariant s.conformal s.bounded ht p z hz') hu y).trans ?_
    rw [mul_assoc,mul_comm]
    exact mul_le_mul_of_nonneg_left (flow_contract s.conformal s.bounded ht z) hC
  let z := Vᗮ.starProjection x
  have hv : z ∈ Vᗮ := (Vᗮ.orthogonalProjectionOnto x).property
  have hr : x-z ∈ V.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    exact Vᗮ.sub_starProjection_mem_orthogonal x
  have hn : ‖x-z‖ ≤ ‖x‖ := by
    unfold z
    rw [← Vᗮ.starProjection_orthogonal_val]
    exact Vᗮᗮ.norm_orthogonalProjectionOnto_apply_le x
  have hd := (Multiple.Expansion.orthogonal_decay s.conformal s.bounded hp ht hv).trans
    (mul_le_mul_of_nonneg_left (Vᗮ.norm_starProjection_apply_le x) (Real.rpow_nonneg ht.1.le p))
  have he : ⟪T x,y⟫ = ⟪T z,y⟫ + ⟪T (x-z),y⟫ := by
    rw [← inner_add_left,← map_add,add_sub_cancel]
  change |⟪T x,y⟫| ≤ _
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hd (norm_nonneg _)))
    ((hc _ hr).trans (mul_le_mul_of_nonneg_left hn hC))).trans_eq ?_)
  unfold C
  ring

end Heat

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
