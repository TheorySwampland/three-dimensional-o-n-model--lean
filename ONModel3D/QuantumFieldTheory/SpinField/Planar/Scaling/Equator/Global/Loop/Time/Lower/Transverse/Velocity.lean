module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Transverse.Axis
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Polarization of the boundary form against a vector with arbitrarily small energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Transverse

open Set Filter Complex
open UniqueCFT.Geometry.Wedge (Flow Motion)
open UniqueCFT.Diamond.Domain
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {V : Flow (Motion H)} {D : TubeAxis H}
    (ha : ∀ (t : ℝ) (x : H), D.act t x = V t x)
    {x y : H}

def Velocity (V : Flow (Motion H)) (x y : H) : Prop :=
  HasDerivAt (fun t : ℝ => V t x) y 0

variable {a b : H}

theorem Velocity.add (hx : Velocity V x y) (ha' : Velocity V a b) :
    Velocity V (x+a) (y+b) := by
  unfold Velocity at *
  simp only [map_add]
  exact hx.add ha'

theorem Velocity.smul (hx : Velocity V x y) (r : ℝ) :
    Velocity V (r • x) (r • y) := by
  unfold Velocity at *
  simp only [← Complex.coe_smul,map_smul]
  exact hx.const_smul (r:ℂ)

theorem Velocity.exchange (hx : Velocity V x y) (ha' : Velocity V a b) :
    (inner ℂ a y).im = (inner ℂ x b).im := by
  unfold Velocity at *
  have h := hx.inner ℂ ha'
  simp only [LinearIsometryEquiv.inner_map_map] at h
  have e := h.unique (hasDerivAt_const (0:ℝ) (inner ℂ x a))
  rw [V.zero] at e
  change inner ℂ x b + inner ℂ y a = 0 at e
  have hf := congrArg Complex.im e
  rw [← inner_conj_symm y a,add_im,conj_im,zero_im] at hf
  linarith only [hf]

include ha

theorem tangent (hx : Velocity V x y) (ha' : Velocity V a b) (t : ℝ) :
    0 ≤ t*t*(inner ℂ x y).im + 2*t*(inner ℂ x b).im + (inner ℂ a b).im := by
  have hc := positive ha ((hx.smul t).add ha')
  rw [← Complex.coe_smul,← Complex.coe_smul,inner_add_left,inner_add_right,inner_add_right,
    inner_smul_left,inner_smul_left,inner_smul_right,inner_smul_right] at hc
  simp only [conj_ofReal,add_im,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,
    hx.exchange ha'] at hc
  linarith only [hc]

theorem annihilate (ha' : Velocity V a b)
    (he : ∀ ε > (0:ℝ), ∃ u v : H, Velocity V u v ∧ ‖u-x‖ ≤ ε ∧ (inner ℂ u v).im ≤ ε) :
    (inner ℂ x b).im = 0 := by
  have hn (t : ℝ) : 0 ≤ 2*t*(inner ℂ x b).im + (inner ℂ a b).im := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    let C := t*t + |2*t| * ‖b‖ + 1
    have hC : 0 < C := add_pos_of_nonneg_of_pos (add_nonneg (mul_self_nonneg _)
      (mul_nonneg (abs_nonneg _) (norm_nonneg _))) one_pos
    let ε := δ/C
    have hε : 0 < ε := div_pos hδ hC
    obtain ⟨u,v,hv,hux,huv⟩ := he ε hε
    have hp := tangent ha hv ha' t
    have h₁ := mul_le_mul_of_nonneg_left huv (mul_self_nonneg t)
    have h₂ : 2*t*((inner ℂ u b).im - (inner ℂ x b).im) ≤ |2*t| * (ε*‖b‖) := by
      rw [← sub_im,← inner_sub_left]
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_im_le_norm _).trans
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hux (norm_nonneg _))))
        (abs_nonneg _)
    have h₃ : ε*C = δ := div_mul_cancel₀ _ hC.ne'
    unfold C at h₃
    linarith only [hp,h₁,h₂,h₃,hε]
  by_contra h
  let t := (-(inner ℂ a b).im - 1)/(2*(inner ℂ x b).im)
  have hneg : 2*t*(inner ℂ x b).im = -(inner ℂ a b).im - 1 := by
    unfold t
    field_simp
  linarith only [hn t,hneg]

end Transverse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
