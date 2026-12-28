module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Sector
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Band

/-! The closed span of odd magnetic words has exactly two coordinates
in the radial band up to the magnetic energy. Their complement
decays under the normalized flow. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg

open Critical Critical.Interaction Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial
open Stress.Fusion.Odd
open Stress.Fusion.Odd.Magnet (base approach leg projection)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ : ℝ}

abbrev Magnetic (K : Kernel 2) (Δ : ℝ) := Space (magneticExtension K) Δ

def odd (K : Kernel 2) (Δ : ℝ) : Submodule ℝ (Magnetic K Δ) :=
  (Submodule.span ℝ (Set.range (fun a : {a : Word // _root_.Odd a.length} =>
    vector (magneticExtension K) Δ a.val))).topologicalClosure

theorem word_odd (K : Kernel 2) (Δ : ℝ) {a : Word} (ha : _root_.Odd a.length) :
    vector (magneticExtension K) Δ a ∈ odd K Δ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨a,ha⟩,rfl⟩)

private def remove (K : Kernel 2) (Δ : ℝ) : Magnetic K Δ →L[ℝ] Magnetic K Δ :=
  ContinuousLinearMap.id ℝ _ - ∑ i : Fin 2,
    (innerSL ℝ (Magnet.state K Δ i)).smulRight (Magnet.state K Δ i)

private theorem remove_apply (x : Magnetic K Δ) :
    remove K Δ x = x - projection K Δ x := by
  simp only [remove,sub_apply,ContinuousLinearMap.id_apply,
    sum_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
    projection,real_inner_comm]

namespace Geometry

variable (h : Geometry K Δ) (hf : Full K Δ) {x : Magnetic K Δ}
include h

theorem projected (x : Magnetic K Δ) :
    Eigen (magneticExtension K) Δ Δ (projection K Δ x) :=
  Submodule.sum_mem (Magnet.level K Δ) fun i _ =>
    Submodule.smul_mem _ _ (h.eigen i)

include hf

theorem orthogonal (hx : x ∈ odd K Δ) :
    x - projection K Δ x ∈ (Band (magneticExtension K) Δ Δ)ᗮ := by
  let E := (Band (magneticExtension K) Δ Δ)ᗮ
  suffices hs : odd K Δ ≤ E.comap (remove K Δ).toLinearMap by
    rw [← remove_apply]
    exact hs hx
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    ((Submodule.isClosed_orthogonal _).preimage (remove K Δ).continuous)
  rintro _ ⟨⟨a,ha⟩,rfl⟩
  let w := vector (magneticExtension K) Δ a
  change remove K Δ w ∈ E
  rw [remove_apply]
  intro y hy
  refine Magnet.band_annihilate h.conformal h.bounded hy ?_
  have ht := (h.projection_limit hf a ha).sub_const (projection K Δ w)
  change Tendsto _ _ (𝓝 (projection K Δ w - projection K Δ w)) at ht
  rw [sub_self] at ht
  refine ht.congr' ?_
  filter_upwards [Layer.eventually_unit] with s hs
  simp only [map_sub,Layer.normalized,smul_apply,h.projected w s hs,
    inv_smul_smul₀ (Real.rpow_pos_of_pos hs.1 _).ne']
  rfl

theorem odd_limit (hΔ : 0 ≤ Δ) (hx : x ∈ odd K Δ) :
    Tendsto (fun t => Layer.normalized (magneticExtension K) Δ t x) (𝓝[>] 0)
      (𝓝 (projection K Δ x)) := by
  have ht := (Threshold.vanish h.conformal h.bounded hΔ (h.orthogonal hf hx)).add_const
    (projection K Δ x)
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [Layer.eventually_unit] with s hs
  rw [Layer.normalized,smul_apply,map_sub,smul_sub,h.projected x s hs,
    inv_smul_smul₀ (Real.rpow_pos_of_pos hs.1 _).ne',sub_add_cancel]

theorem odd_sector (hx : x ∈ odd K Δ) (hy : ⟪x,Magnet.state K Δ 1⟫_ℝ = 0) :
    x ∈ sector Δ (Magnet.state K Δ 0) := by
  have hz := h.orthogonal hf hx
  change x - ⟪x,Magnet.state K Δ 0⟫_ℝ • Magnet.state K Δ 0 ∈
    (Band (magneticExtension K) Δ Δ)ᗮ
  simpa only [projection,Fin.sum_univ_two,hy,zero_smul,add_zero] using hz

end Geometry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg
end
