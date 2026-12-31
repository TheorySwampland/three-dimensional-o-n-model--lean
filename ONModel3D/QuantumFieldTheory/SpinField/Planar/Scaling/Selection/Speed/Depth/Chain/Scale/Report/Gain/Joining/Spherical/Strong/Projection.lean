module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Strong.Error

/-! Projection to a fixed energy height lying in a reference gap preserves strong convergence. The approximation uses a single positive time and the inverse orbit on the reference band. -/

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
open Thermal.Infrared.Energy (commute_projection)
open Stress.Insertion.Radial (band_lower band_invariant band_restore)
open Stress.Multiple.Expansion (orthogonal_decay)

variable {I : Type*} {l : Filter I} {k : I → Kernel 2} {δ : I → ℝ}
    {P : I → FieldLaw 2}
    {v w : ∀ i, Hall (k i) (δ i)} {v₀ w₀ : Hall K Δ}
    {B p q d D : ℝ}


namespace Forecast

theorem cheap (s : Data Q K Δ) (hd : d < p) (hD : p < D)
    (hd' : layer K Δ p = layer K Δ d) (hD' : layer K Δ D = layer K Δ p)
    [FiniteDimensional ℝ (layer K Δ p)] (hp : 0 ≤ p) (x : Hall K Δ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ B > (1:ℝ), ∃ a : Combination, cost p B x (labels K Δ a) < ε := by
  obtain ⟨B,hB,hb⟩ := small_time hd hD ‖x‖ he
  have ht := unit_inv hB
  let V := layer K Δ p
  let y := V.starProjection x
  have hy : y ∈ layer K Δ d := by rw [← hd']; exact V.starProjection_apply_mem x
  obtain ⟨z,_,hz,hz'⟩ := band_restore s.conformal s.bounded hy ht
  have hh : x - y ∈ (layer K Δ D)ᗮ := by rw [hD']; exact V.sub_starProjection_mem_orthogonal x
  have hr : ‖x-y‖ ≤ ‖x‖ := by
    unfold y
    rw [← V.starProjection_orthogonal_val]
    exact Vᗮ.norm_orthogonalProjectionOnto_apply_le _
  have ht' := (orthogonal_decay s.conformal s.bounded (hp.trans hD.le) ht hh).trans
    (mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg ht.1.le _))
  have hl := hz'.trans (mul_le_mul_of_nonneg_right (V.norm_starProjection_apply_le x)
    (Real.rpow_nonneg ht.1.le _))
  have hz'' : cost p B x z < ε := by
    unfold cost radial
    rw [hz]
    refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left ht'
      (Real.rpow_nonneg ht.1.le _)) (mul_le_mul_of_nonneg_left hl
        (Real.rpow_nonneg ht.1.le _))) ?_
    rw [mul_comm ‖x‖,← mul_assoc,← mul_assoc,
      ← Real.rpow_add ht.1,← Real.rpow_add ht.1,add_comm (-p),← sub_eq_add_neg,← sub_eq_add_neg]
    exact hb
  have hc : Continuous (cost p B x) := by unfold cost; fun_prop
  obtain ⟨_,ha,⟨a,rfl⟩⟩ := mem_closure_iff_nhds.mp (point_dense K Δ z) _
    ((hc.tendsto z).eventually (gt_mem_nhds hz''))
  exact ⟨B,hB,a,ha⟩

end Forecast

open Forecast (layer)

def CutsAt (l : Filter I) (p : ℝ) (A : ∀ i, Hall (k i) (δ i) →L[ℝ] Hall (k i) (δ i)) :
    Prop :=
  ∀ᶠ i in l, ∃ _ : FiniteDimensional ℝ (layer (k i) (δ i) p),
    A i = (layer (k i) (δ i) p).starProjection

theorem Strong.project (u : Motion l P k δ Q K Δ) (hd : d < p) (hD : p < D)
    (hd' : layer K Δ p = layer K Δ d) (hD' : layer K Δ D = layer K Δ p)
    [FiniteDimensional ℝ (layer K Δ p)] (hp : 0 ≤ p)
    {A : ∀ i, Hall (k i) (δ i) →L[ℝ] Hall (k i) (δ i)}
    (hA : CutsAt l p A) (h : Strong l v v₀) :
    Strong l (fun i => A i (v i)) ((layer K Δ p).starProjection v₀) := by
  obtain ⟨C,hC⟩ := h.weak.1
  refine Strong.closure u ⟨C,?_⟩ ?_
  · filter_upwards [hC,hA] with i hi ha
    obtain ⟨_,ha⟩ := ha
    rw [ha]
    exact (Submodule.norm_starProjection_apply_le _ _).trans hi
  intro ε he
  obtain ⟨B,hB,a,ha⟩ := Forecast.cheap u.base hd hD hd' hD' hp v₀ he
  refine ⟨_,_,(u.label a).step u hB,(Forecast.compare u.base hp hB _ _).trans_lt ha,?_⟩
  filter_upwards [u.near,hA,(Forecast.limit u hB h (u.label a) p).eventually_le_const ha]
    with i hi hf ht
  obtain ⟨_,hf⟩ := hf
  rw [hf]
  exact (Forecast.compare hi hp hB _ _).trans ht

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
