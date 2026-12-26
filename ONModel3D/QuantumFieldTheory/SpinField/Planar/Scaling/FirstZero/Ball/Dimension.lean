module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Dimension.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Dimension.Invert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Window.Inside
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Interior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Positive
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Rescale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Strict

/-! A common positive increment leaves room for a dilation greater
than one. Comparing the first parameters at these two sources fixes
the exponent in the inversion formula. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball

open Critical Collision Filter QFTInfra.Foundation
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
  {δ Δ H r ε : ℝ} {A : Source} {T : RealTest →ₗ[ℝ] RealTest}

private theorem positive_dilation (h : Input ν S z μ Δ) {D : Set (Point 2)}
    (ho : IsOpen D) (hne : D.Nonempty) (ha : SupportedIn D A) (he : 0 < ε) :
    ∃ B ∈ patch D A ε, 0 < first μ B ∧
      ∃ t : Spacing, 1 < t.val ∧ rescale t B ∈ patch D A ε := by
  obtain ⟨W,hw,hn,U,hu,hs,hW⟩ := reserve ho hne ha
  obtain ⟨c,hc,hsize⟩ := small_smul he (fun _ => W)
  have hb : SupportedIn D (fun _ => c • W) := hw.smul hc.le
  have hp := first_pos_of_strict (regular h) (ha.add hb).valid
    (strict_coefficient (regular h) h.strict ha.valid (hb.valid 0) (smul_ne_zero hc.ne' hn))
  have hr := interior ho ha hw hu hs hW hc hsize
  refine ⟨_,⟨_,hb,hsize,rfl⟩,hp,?_⟩
  exact ((show ∀ᶠ t in 𝓝[>] (⟨1,one_pos⟩ : Spacing), 1 < t.val from self_mem_nhdsWithin).and
    (hr.filter_mono nhdsWithin_le_nhds)).exists

private theorem exponent {x a : ℝ} (hx : 1 < x) (ha : 0 < a)
    (he : (x ^ Δ)^2 * a = (x ^ (2*δ))^2 * ((x⁻¹ ^ Δ)^2 * a)) : δ = Δ := by
  have hp := zero_lt_one.trans hx
  rw [← mul_assoc,Real.inv_rpow hp.le,← mul_pow] at he
  have ht := Real.rpow_pos_of_pos hp Δ
  have hs := (sq_eq_sq₀ ht.le (mul_nonneg (Real.rpow_nonneg hp.le _) (inv_nonneg.mpr ht.le))).mp
    (mul_right_cancel₀ ha.ne' he)
  rw [← div_eq_mul_inv,eq_div_iff ht.ne',← Real.rpow_add hp,Real.rpow_right_inj hp hx.ne'] at hs
  linarith only [hs]

theorem dimension (h : Input ν S z μ Δ) (hs : Shape H r) (ht : Acts δ T)
    (ha : SupportedIn (axialBall H r) A) (he : 0 < ε)
    (hc : Local.Common μ μ (axialBall H r) T A ε) : δ = Δ := by
  obtain ⟨B,hB,hp,t,hgt,hr⟩ := positive_dilation h hs.isOpen hs.nonempty ha he
  have hb := supported_of_patch ha hB
  have hx := inverted_rescale t (ht.inverted hs hb) (ht.inverted hs (supported_of_patch ha hr))
  have hv := (ht.supported hs hb).valid
  have hv' := valid_rescale hv (⟨t.val⁻¹,inv_pos.mpr t.property⟩ : Spacing)
  have hh := hc _ hr
  rw [first_rescale h hb.valid,hx,
    first_source_smul (continuous_generator (regular h) hv').continuousAt
      (Real.rpow_pos_of_pos t.property (2*δ)),first_rescale h hv,← hc B hB] at hh
  exact exponent hgt hp hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball
