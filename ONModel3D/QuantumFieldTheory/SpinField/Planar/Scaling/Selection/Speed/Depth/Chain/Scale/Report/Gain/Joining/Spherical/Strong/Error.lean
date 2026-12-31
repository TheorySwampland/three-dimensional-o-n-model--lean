module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Strong.Closure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Band

/-! Compare a finite radial projection with one known image. The expression on the right uses only ordinary positive-time steps. -/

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

abbrev layer (K : Kernel 2) (Δ p : ℝ) := Band (magneticExtension K) Δ p

def cost (p B : ℝ) (x z : Hall K Δ) : ℝ :=
  (B⁻¹)^(-p) * ‖radial K Δ B (x - radial K Δ B z)‖ + (B⁻¹)^p * ‖z‖

theorem compare (s : Data Q K Δ) (hp : 0 ≤ p) (hB : 1 < B)
    [FiniteDimensional ℝ (layer K Δ p)] (x z : Hall K Δ) :
    ‖(layer K Δ p).starProjection x - radial K Δ B z‖ ≤ cost p B x z := by
  let V := layer K Δ p
  let T := radial K Δ B
  have ht := unit_inv hB
  have hi := band_invariant s.conformal s.bounded ht p
  have hc (y) : V.starProjection (T y) = T (V.starProjection y) :=
    commute_projection _ _ (flow_symm s.conformal s.bounded ht) hi hi y
  have hl : ‖V.starProjection (x - T z)‖ ≤ (B⁻¹)^(-p) * ‖T (x-T z)‖ := by
    refine (band_lower s.conformal s.bounded (V.starProjection_apply_mem _) ht).trans ?_
    change _ * ‖T _‖ ≤ _
    rw [← hc]
    exact mul_le_mul_of_nonneg_left (V.norm_starProjection_apply_le _)
      (Real.rpow_nonneg ht.1.le _)
  have hz : ‖z - V.starProjection z‖ ≤ ‖z‖ := by
    rw [← V.starProjection_orthogonal_val]
    exact Vᗮ.norm_orthogonalProjectionOnto_apply_le _
  have hh := (orthogonal_decay s.conformal s.bounded hp ht
    (V.sub_starProjection_mem_orthogonal z)).trans
    (mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg ht.1.le _))
  have he : V.starProjection x - T z =
      V.starProjection (x-T z) - T (z-V.starProjection z) := by
    rw [map_sub,map_sub,hc]
    abel
  change ‖V.starProjection x - T z‖ ≤ _
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add hl hh)

theorem limit (u : Motion l P k δ Q K Δ) (hB : 1 < B)
    (h : Strong l v v₀) (g : Strong l w w₀) (p : ℝ) :
    Tendsto (fun i => cost p B (v i) (w i)) l (𝓝 (cost p B v₀ w₀)) :=
  (((h.sub (g.step u hB)).step u hB).norm.const_mul _).add (g.norm.const_mul _)

theorem small_time (hd : d < p) (hD : p < D) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ B > (1:ℝ), (B⁻¹)^(D-p)*C + (B⁻¹)^(p-d)*C < ε := by
  have ht (a : ℝ) (ha : 0 < a) :
      Tendsto (fun t : ℝ => t^a*C) (𝓝[>] 0) (𝓝 0) := by
    have hh := (((Real.continuous_rpow_const ha.le).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).mul_const C
    rwa [Real.zero_rpow ha.ne',zero_mul] at hh
  have hh := (ht _ (sub_pos.mpr hD)).add (ht _ (sub_pos.mpr hd))
  rw [zero_add] at hh
  have hm : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (nhdsWithin_le_nhds (s := Set.Ioi 0)) (gt_mem_nhds one_pos)
  obtain ⟨t,⟨ht₀,ht₁⟩,ht'⟩ := ((eventually_mem_nhdsWithin.and hm).and
    (hh.eventually (gt_mem_nhds he))).exists
  exact ⟨t⁻¹,(one_lt_inv₀ ht₀).mpr ht₁,by rwa [inv_inv]⟩

end Forecast

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
