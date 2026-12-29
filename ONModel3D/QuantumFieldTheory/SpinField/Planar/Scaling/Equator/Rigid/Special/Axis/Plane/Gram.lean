module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane.Extend
import Mathlib.Tactic.FieldSimp

/-! On the positive real axis the Gram matrix fixes inversion on the
exponential vectors before any choice of a holomorphic branch. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane

open Filter Set MeasureTheory Spectral
open UniqueCFT.GNS.Spectrum.Wick (SameGram)
open scoped InnerProductSpace ComplexConjugate

variable {q r s : ℝ}

theorem real_inner (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) :
    ⟪wave q r,wave q s⟫_ℂ = ↑((1/(r+s))^q * Real.Gamma q) := by
  rw [L2.inner_def,← Spectral.laplace hq (add_pos hr hs),← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [wave_value hq (show 0 < (r:ℂ).re from hr),
    wave_value hq (show 0 < (s:ℂ).re from hs)] with x hx hy
  have hp (a : ℝ) : point a x = (Real.exp (-(a*x)) : ℂ) := by
    rw [point,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_mul]
  rw [hx,hy,RCLike.inner_apply,hp,hp,Complex.conj_ofReal,← Complex.ofReal_mul,← Real.exp_add]
  congr 2
  ring

private theorem law (q : ℝ) (hr : 0 < r) (hs : 0 < s) :
    r ^ (-q) * s ^ (-q) * (1/(r⁻¹+s⁻¹))^q = (1/(r+s))^q := by
  rw [Real.rpow_neg hr.le,Real.rpow_neg hs.le,← Real.inv_rpow hr.le,← Real.inv_rpow hs.le,
    ← Real.mul_rpow (by positivity) (by positivity),← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

theorem gram (hq : 0 < q) :
    ∃ U : H q →L[ℂ] H q, ‖U‖ ≤ 1 ∧
      ∀ a : ℝ, 0 < a → U (wave q a) = (↑(a^(-q)) : ℂ) • wave q (↑(a⁻¹)) := by
  let f (a : Ioi (0:ℝ)) := wave q a.val
  let g (a : Ioi (0:ℝ)) := (↑(a.val^(-q)) : ℂ) • wave q (↑(a.val⁻¹))
  have hg : SameGram f g := by
    intro a b
    unfold g f
    rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,
      real_inner hq a.property b.property,real_inner hq (inv_pos.mpr a.property) (inv_pos.mpr b.property),
      ← Complex.ofReal_mul,← Complex.ofReal_mul,← mul_assoc,← mul_assoc,law q a.property b.property]
  obtain ⟨U,hU,h⟩ := extend hg
  exact ⟨U,hU,fun a ha => h ⟨a,ha⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane
