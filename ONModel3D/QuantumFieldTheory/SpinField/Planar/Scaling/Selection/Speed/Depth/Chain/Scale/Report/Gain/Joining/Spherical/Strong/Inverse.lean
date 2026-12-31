module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Strong.Projection

/-! On the chosen band, restoring a fixed amount of radial contraction preserves strong convergence. This is used on the dual labels, so the varying input need only converge weakly. -/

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

open Filter Network.Flow
open Network.Flow.Cut (Combination Label norm_of_pair)
open Stress.Insertion.Radial (Band UnitRadius flow flow_symm flow_contract)
open scoped Topology
open Stress.Insertion.Radial (band_lower)

variable {I : Type*} {l : Filter I} {k : I → Kernel 2} {δ : I → ℝ}
    {P : I → FieldLaw 2}
    {v w : ∀ i, Hall (k i) (δ i)} {v₀ w₀ : Hall K Δ}
    {B p q d D : ℝ}


open Forecast (layer)

theorem Strong.restore (u : Motion l P k δ Q K Δ) (hd : d < p) (hD : p < D)
    (hd' : layer K Δ p = layer K Δ d) (hD' : layer K Δ D = layer K Δ p)
    [FiniteDimensional ℝ (layer K Δ p)] (hp : 0 ≤ p)
    {A : ∀ i, Hall (k i) (δ i) →L[ℝ] Hall (k i) (δ i)}
    (hA : CutsAt l p A) (hB : 1 < B)
    (hv₀ : v₀ ∈ layer K Δ p) (hv : ∀ᶠ i in l, v i ∈ layer (k i) (δ i) p)
    (h : Strong l (fun i => radial (k i) (δ i) B (v i)) (radial K Δ B v₀)) :
    Strong l v v₀ := by
  let C := (B⁻¹)^(-p)
  have ht := unit_inv hB
  have hc : 0 ≤ C := Real.rpow_nonneg ht.1.le _
  obtain ⟨M,hM⟩ := h.weak.1
  refine Strong.closure u ⟨C*M,?_⟩ ?_
  · filter_upwards [u.near,hv,hM] with i hi hvi hmi
    exact (band_lower hi.conformal hi.bounded hvi ht).trans
      (mul_le_mul_of_nonneg_left hmi hc)
  intro ε he
  let η := ε/(C+1)
  have hη : 0 < η := div_pos he (by positivity)
  have hη' : η < ε := div_lt_self he (lt_add_of_pos_left _ (by
    exact Real.rpow_pos_of_pos ht.1 _))
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := Metric.mem_closure_iff.mp (point_dense K Δ v₀) η hη
  rw [dist_eq_norm_sub] at ha
  have hh := (u.label a).project u hd hD hd' hD' hp hA
  let Z := (layer K Δ p).starProjection
  have hz : ‖v₀ - Z (labels K Δ a)‖ < η := by
    have hy := (layer K Δ p).norm_starProjection_apply_le (v₀-labels K Δ a)
    rw [map_sub,Submodule.starProjection_eq_self_iff.mpr hv₀] at hy
    exact hy.trans_lt ha
  have hf : ‖radial K Δ B v₀ - radial K Δ B (Z (labels K Δ a))‖ < η := by
    rw [← map_sub]
    exact (flow_contract u.base.conformal u.base.bounded ht _).trans_lt hz
  refine ⟨_,_,hh,hz.trans hη',?_⟩
  filter_upwards [u.near,hv,hA,(h.sub (hh.step u hB)).norm.eventually_le_const hf]
    with i hi hvi hai hi'
  obtain ⟨_,hai⟩ := hai
  have hy : A i (labels (k i) (δ i) a) ∈ layer (k i) (δ i) p := by
    rw [hai]
    exact Submodule.starProjection_apply_mem _ _
  have hh' := band_lower hi.conformal hi.bounded
    ((layer (k i) (δ i) p).sub_mem hvi hy) ht
  rw [map_sub] at hh'
  refine hh'.trans ((mul_le_mul_of_nonneg_left hi' hc).trans ?_)
  unfold η
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < C+1)]
  linarith only [he]

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
