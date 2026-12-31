module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Plate.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace.Current
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Near the pole both jumps vanish. Elsewhere the small second
operator commutes through the insertion on both planes, reducing
the comparison to two vacuum matrix elements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion

open Filter MeasureTheory UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Inclusion (Ground)
open WallFilter.Plane (Annular Region opposite)
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ℝ × ℂ → Motion H} {p : ℝ → H →L[ℂ] H}
    {G : Ground H} {V : Motion H} {l : Flow (Motion H)}
    {A B : H →L[ℂ] H} {v w : H} {r b d e q : ℝ}
    {g : Germ R p (Fin 3)}

local notation "U₀" => time R
local notation "Ω₀" => G.vacuum
local notation "σ₀" => V.conjStarAlgEquiv


namespace Plate.Identity

variable (h : Identity (l := l) G V g) {y : ℂ}

private theorem norm_inverse (hy : y ≠ 0) : ‖(‖y‖^2)⁻¹ • y‖ = ‖y‖⁻¹ := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  have hn := norm_ne_zero_iff.mpr hy
  field_simp

include h

private theorem split {A B : H →L[ℂ] H}
    (hb : B.adjoint (A Ω₀) ∈ orbit U₀)
    (he : Trace.jump g Ω₀ B.adjoint (A Ω₀) 0 y = 0) :
    Trace.jump g (B Ω₀) A Ω₀ 0 y =
      conj (Trace.trace g (B.adjoint (A Ω₀)) Ω₀ 0 y) - Trace.trace g (A.adjoint (B Ω₀)) Ω₀ 0 y := by
  rw [Trace.jump,ContinuousLinearMap.adjoint_adjoint,sub_eq_zero] at he
  rw [Trace.jump,← he,h.hermitian h.fixed hb _]

theorem compare (_hr : 0 < r) (hb : 0 < b) (ha : Annular G U₀ V l r b A)
    (hd : 0 < d) (_he : 0 < e) (hs : d ≤ 1/(256*b)) (hc : Annular G U₀ V l d e B)
    (hy : y ≠ 0) :
    ((‖y‖ ^ 6 : ℝ) : ℂ) * Trace.jump g (B Ω₀) A Ω₀ 0 y =
      Trace.jump g (σ₀ B Ω₀) (σ₀ A) Ω₀ 0 ((‖y‖^2)⁻¹ • y) := by
  have hA := ha.direct h.region
  have hA' := ha.inverse h.region
  have hB := hc.direct h.region
  have hB' := hc.inverse h.region
  have h₁ := smooth_orbit hA h.fixed
  have h₂ := smooth_orbit hB h.fixed
  have h₃ := smooth_orbit hA' h.fixed
  have h₄ := smooth_orbit hB' h.fixed
  have hm : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rcases le_total ‖y‖ (b⁻¹/2/4) with hsmall|hlarge
  · have hfar : 4*b ≤ ‖(‖y‖^2)⁻¹ • y‖ := by
      rw [norm_inverse hy,le_inv_comm₀ (by positivity) hm]
      rw [mul_inv_rev]
      linarith only [hsmall,inv_pos.mpr hb]
    rw [h.interior (by positivity) (complement h.region hb hA hA') h₂ h.fixed y hsmall,
      mul_zero,h.exterior hb hA' h₄ h.fixed _ hfar]
  have hdy : 8*d ≤ ‖y‖ := by
    rw [one_div,mul_inv_rev] at hs
    linarith only [hs,hlarge,inv_pos.mpr hb]
  have hdy' : ‖(‖y‖^2)⁻¹ • y‖ ≤ d⁻¹/2/4 := by
    have h₀ := (inv_le_inv₀ hm (by positivity : 0 < 8*d)).mpr hdy
    rw [mul_inv_rev] at h₀
    rw [norm_inverse hy]
    linarith only [h₀]
  have hB'' : σ₀ (σ₀ B) ∈ smooth U₀ (G.net.alg (near d)) := by
    rw [twice h.region]
    exact hB
  have hm' := complement h.region hd hB' hB''
  have h₅ := smooth_orbit (Trace.smooth_adjoint hB) h₁
  have h₆ := smooth_orbit (Trace.smooth_adjoint hB') h₃
  have h₇ := smooth_orbit (Trace.smooth_adjoint hA) h₂
  have h₈ := smooth_orbit (Trace.smooth_adjoint hA') h₄
  have hv := h.invert (v := B.adjoint (A Ω₀)) h₅ (by rw [product h.region]; exact h₆) hy
  have hw := h.invert (v := A.adjoint (B Ω₀)) h₇ (by rw [product h.region]; exact h₈) hy
  rw [product h.region] at hv hw
  rw [h.split h₅ (h.exterior hd (Trace.smooth_adjoint hB) h.fixed h₁ y
      (by linarith only [hdy,hd])),
    h.split h₆ (h.interior (by positivity) (Trace.smooth_adjoint hm') h.fixed h₃ _ hdy'),
    mul_sub,hw,← hv,map_mul,Complex.conj_ofReal]

end Plate.Identity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion
end
