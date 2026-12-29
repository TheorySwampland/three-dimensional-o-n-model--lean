module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Embedding.Packet

/-! The trace spectral embedding is determined on positive Euclidean
points in the original magnetic reflection space. In particular all
its vacuum vectors come from the integrated divergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical MeasureTheory QFTInfra.Foundation
open Critical.Rotation (Plane orbit orbitOffset orbitOffset_val orbit_gram coefficient EnergyPoint)
open NonGaussian.Harmonic.Magnetic (length length_pos)
open NonGaussian.Harmonic.Spectrum (Law place place_time)
open Equator.Rigid.Special.Axis.Embedding (packet packet_inner packet_total)
open UniqueCFT.GNS.Spectrum.Wick (SameGram)
open scoped InnerProductSpace

variable {Q : FieldLaw 2} {B : Reflection Q} {F : Entries} {D : ℝ}
    {A : FieldLaw 2 → ℝ} {σ : Measure EnergyPoint}

def Bounds.atSite (h : Bounds B F D) (z : Equator.Rigid.Special.Axis.Embedding.Site) : B.Space :=
  orbit (B.mirrors.axis 0) 0 z.2 (h.leg z.1)

private theorem at_offset (h : Bounds B F D) (z : Equator.Rigid.Special.Axis.Embedding.Site) {u : ℝ} (hu : 0 < u) (hz : u ≤ z.1) :
    h.atSite z = orbit (B.mirrors.axis 0) (z.1.val-u) z.2 (h.leg u) := by
  have ht := sub_nonneg.mpr hz
  have he : orbitOffset 0 0 z.2 + orbitOffset 0 (z.1.val-u) 0 = orbitOffset 0 (z.1.val-u) z.2 := by
    apply Subtype.ext
    change (orbitOffset 0 0 z.2).val + (orbitOffset 0 (z.1.val-u) 0).val = _
    rw [orbitOffset_val 0 le_rfl,orbitOffset_val 0 ht,orbitOffset_val 0 ht,
      zero_smul,zero_add,map_zero,add_zero,add_comm]
  have her := h.leg_time hu ht
  rw [add_sub_cancel] at her
  rw [Bounds.atSite,← her,Reflection.time,orbit,orbit,← (B.mirrors.axis 0).translate_add,he]
  rfl

variable {h : Bounds B F D} (hs : Spherical h)
    (ha : ∀ r > (0:ℝ), ‖h.leg (r/2)‖^2 = (r^6)⁻¹ * A (action (Real.log r) Q))
    (hσ : Law (kernel A Q) σ)

include hs ha hσ

theorem Spherical.gram : SameGram (packet hσ) h.atSite := by
  intro z w
  let u := min z.1.val w.1.val
  have hu : 0 < u := lt_min z.1.property w.1.property
  have hz : u ≤ z.1 := min_le_left _ _
  have hw : u ≤ w.1 := min_le_right _ _
  let s := z.1.val-u
  let t := w.1.val-u
  have hc := hs.coeff (d := 2*u) (mul_pos two_pos hu)
    (add_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hw)) (w.2-z.2)
  have hp : place (w.1.val+z.1.val) (w.2-z.2) ≠ 0 := by
    intro he
    have he' := congrFun he 0
    rw [place_time,Pi.zero_apply] at he'
    exact (add_pos w.1.property z.1.property).ne' he'
  rw [show 2*u/2 = u by ring,
    show 2*u+(s+t) = w.1.val+z.1.val by unfold s t; ring,ha _ (length_pos hp)] at hc
  rw [packet_inner,at_offset h z hu hz,at_offset h w hu hw,
    orbit_gram _ _ (sub_nonneg.mpr hz) (sub_nonneg.mpr hw),hc,kernel]

theorem Spherical.embedding :
    ∃ J : Lp ℂ 2 σ →ₗᵢ[ℂ] B.Space, ∀ z, J (packet hσ z) = h.atSite z :=
  ⟨(hs.gram ha hσ).isometry (packet_total hσ),
    (hs.gram ha hσ).isometry_apply (packet_total hσ)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
end
