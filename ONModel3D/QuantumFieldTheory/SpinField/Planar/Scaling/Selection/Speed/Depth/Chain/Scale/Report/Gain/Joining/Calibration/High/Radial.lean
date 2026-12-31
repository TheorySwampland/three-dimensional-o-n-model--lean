module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Comparison
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Energy.Projection

/-! The splitting uses a fixed orthogonal projection on the base spectrum.
The two edges can surround any prescribed spectral height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Critical Network.Flow
open Network.Eliminate (low)
open Equator.Rigid (normalizedKernel)
open Stress.Insertion.Radial (UnitRadius band_lower band_invariant flow_symm)
open Stress.Multiple.Expansion (orthogonal_decay)
open scoped InnerProductSpace

variable {Q : FieldLaw 2} {Δ p q d B γ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]

theorem radial_split (s : Letter.Packet.Field.Radial.System Q Δ)
    (hB : 1 < B) (hq : 0 ≤ q) (hp : low Q Δ p = low Q Δ d)
    (he : low Q Δ q = low Q Δ p) (hγ : B^d < γ) (hγ' : γ < B^q) :
    Split (γ • radial (normalizedKernel Q) Δ B) (low Q Δ p).starProjection
      (B^d/γ) (γ/B^q) := by
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  have hB₀ := one_pos.trans hB
  have hγ₀ := (Real.rpow_pos_of_pos hB₀ d).trans hγ
  have ht : UnitRadius B⁻¹ := ⟨inv_pos.mpr hB₀,inv_le_one_of_one_le₀ hB.le⟩
  let W := low Q Δ p
  refine ⟨⟨by positivity,(div_lt_one hγ₀).mpr hγ⟩,
    ⟨by positivity,(div_lt_one (by positivity)).mpr hγ'⟩,?_,?_,?_⟩
  · intro x
    rw [_root_.smul_apply,map_smul,_root_.smul_apply]
    exact congrArg (γ • ·) (Thermal.Infrared.Energy.commute_projection (W := W)
      _ _ (flow_symm hc hb ht) (band_invariant hc hb ht p) (band_invariant hc hb ht p) x)
  · intro x
    have hx : W.starProjection x ∈ low Q Δ d := hp ▸ W.starProjection_apply_mem x
    have h := band_lower hc hb hx ht
    rw [Real.inv_rpow hB₀.le,Real.rpow_neg hB₀.le,inv_inv] at h
    rw [_root_.smul_apply,norm_smul_of_nonneg hγ₀.le,← mul_assoc,div_mul_cancel₀ _ hγ₀.ne']
    exact h
  intro x
  have hx : x - W.starProjection x ∈ (low Q Δ q)ᗮ := by
    rw [he]
    exact W.sub_starProjection_mem_orthogonal x
  have h := orthogonal_decay hc hb hq ht hx
  rw [Real.inv_rpow hB₀.le] at h
  rw [_root_.smul_apply,norm_smul_of_nonneg hγ₀.le,div_eq_mul_inv,mul_assoc]
  exact mul_le_mul_of_nonneg_left h hγ₀.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
