module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Radial
import NonzeroQFT.RegularityMoment

/-! The localization of either test is a translated unit-mass dilation.
Its support radius scales with the width. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent

open Critical Scaling Scaling.Collision QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt shiftProbe)

theorem localize_apply (f : Fin 2 → RealTest) (x : Point 2) (u : Spacing) (i : Fin 2)
    (y : Point 2) : localize f x u i y = (u.val ^ 3)⁻¹ * f i (u.val⁻¹ • (y - x)) := rfl

theorem IsProbabilityTest.bump {f : RealTest} (hf : IsProbabilityTest f) :
    ∃ R : ℝ, 0 < R ∧ IsUnitBumpAt f 0 R := by
  obtain ⟨R,hR⟩ := hf.1.isCompact.isBounded.subset_closedBall 0
  exact ⟨max 1 R, zero_lt_one.trans_le (le_max_left ..), hf.2.1, hf.2.2,
    (subset_tsupport _).trans (hR.trans (Metric.closedBall_subset_closedBall (le_max_right ..)))⟩

theorem localize_bump {f : Fin 2 → RealTest} {i : Fin 2} {R : ℝ}
    (hf : IsUnitBumpAt (f i) 0 R) (x : Point 2) (u : Spacing) :
    IsUnitBumpAt (localize f x u i) x (u.val * R) := by
  let v : Spacing := ⟨u.val⁻¹, inv_pos.mpr u.property⟩
  have he : localize f x u i = shiftProbe x (Radial.density v (f i)) := by
    ext y
    rw [localize_apply, ← inv_pow]
    rfl
  have hb : IsUnitBumpAt (Radial.density v (f i)) 0 (v.val⁻¹ * R) :=
    Radial.density_bump v (by rw [smul_zero]; exact hf)
  rw [he]
  simpa only [v, inv_inv, zero_add] using hb.shift x

theorem IsProbabilityTest.localize {f : Fin 2 → RealTest} {i : Fin 2}
    (hf : IsProbabilityTest (f i)) (x : Point 2) (u : Spacing) :
    IsProbabilityTest (localize f x u i) := by
  obtain ⟨R, _, hb⟩ := hf.bump
  have h := localize_bump hb x u
  exact ⟨h.hasCompactSupport, h.nonneg, h.mass⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent
