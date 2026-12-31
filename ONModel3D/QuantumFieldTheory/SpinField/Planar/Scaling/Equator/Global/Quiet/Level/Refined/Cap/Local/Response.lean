module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Blend.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Blend.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! A local form is determined on the opposite algebra by its real
vacuum row. The imaginary response on every self-adjoint preparation
is exactly zero. These statements need no differentiable orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local

open UniqueCFT.Entropy.PulseWord.Algebra
open Refined.Blend (Affine Prepared acted)
open Corner.Mix (Together)
open ContinuousLinearMap
open Complex (I)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {F G : H → ℝ} {Y : H →L[ℂ] H}

def response (F : H → ℝ) (Ω x : H) := (F (Ω+x) - F (Ω-x))/4

theorem response_square (h : Affine M Ω F) (hy : Y ∈ M.commutant) :
    response F Ω ((star Y * Y) Ω) = F (Y Ω) := by
  let W := star Y * Y
  have hw : W ∈ M.commutant := mul_mem (star_mem hy) hy
  have hs : star W = W := by simp [W]
  have ht : Together M ((1+W) Ω) 0 ((1-W) Ω) (((2:ℝ):ℂ) • Y Ω) := by
    intro a ha
    rw [acted (add_mem (one_mem _) hw) ha,acted (sub_mem (one_mem _) hw) ha,
      Read.Mix.expect_smul,acted hy ha,show expect (0:H) a = 0 by simp [expect_apply]]
    change expect Ω (_ * _ * a) + 0 = expect Ω (_ * _ * a) + _ * expect Ω (W*a)
    simp only [star_add,star_sub,star_one,hs,add_mul,sub_mul,mul_add,mul_sub,one_mul,mul_one,
      map_add,map_sub,Complex.ofReal_ofNat]
    ring
  have hp : Blend.Prepared M Ω (Y Ω) := ⟨_,hy,rfl⟩
  have he := h.pair ⟨_,add_mem (one_mem _) hw,rfl⟩ ⟨0,zero_mem _,rfl⟩
    ⟨_,sub_mem (one_mem _) hw,rfl⟩ (hp.smul _) ht
  rw [h.scale hp 2 two_pos,_root_.zero_apply,h.zero,add_apply,sub_apply,one_apply_eq_self] at he
  change (F (Ω+W Ω) - F (Ω-W Ω))/4 = _
  linarith only [he]

theorem response_imaginary (h : Affine M Ω F) (hy : Y ∈ M.commutant) (hs : star Y = Y) :
    response F Ω (I • Y Ω) = 0 := by
  have hY : I • Y ∈ M.commutant := M.commutant.toStarSubalgebra.smul_mem hy _
  have hm := add_mem (one_mem M.commutant) hY
  have hn := sub_mem (one_mem M.commutant) hY
  have he : star (1 + I • Y) * (1 + I • Y) = star (1 - I • Y) * (1 - I • Y) := by
    simp only [star_add,star_sub,star_one,star_smul,Complex.star_def,Complex.conj_I,
      hs,neg_smul,← sub_eq_add_neg,sub_neg_eq_add]
    rw [sub_mul,one_mul,mul_add,mul_one,add_mul,one_mul,mul_sub,mul_one]
    abel
  have ht : Together M ((1+I • Y) Ω) 0 ((1-I • Y) Ω) 0 := by
    intro a ha
    rw [acted hm ha,acted hn ha,he]
  have hz : Blend.Prepared M Ω 0 := ⟨0,zero_mem _,rfl⟩
  have hb := h.pair ⟨_,hm,rfl⟩ hz ⟨_,hn,rfl⟩ hz ht
  rw [add_apply,sub_apply,one_apply_eq_self,_root_.smul_apply] at hb
  unfold response
  linarith only [hb]

theorem agree (h : Affine M Ω F) (g : Affine M Ω G)
    (hs : ∀ Z ∈ M.commutant, star Z = Z → response F Ω (Z Ω) = response G Ω (Z Ω))
    {x : H} (hx : Blend.Prepared M Ω x) : F x = G x := by
  obtain ⟨Y,hY,rfl⟩ := hx
  exact (response_square h hY).symm.trans ((hs _ (mul_mem (star_mem hY) hY) (by simp)).trans
    (response_square g hY))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local
end
