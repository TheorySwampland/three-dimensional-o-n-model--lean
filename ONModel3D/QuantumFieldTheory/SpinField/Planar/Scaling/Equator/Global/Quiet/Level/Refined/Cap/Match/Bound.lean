module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Pass.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transfer.Result
public import UniqueCFT.Conformal.Modular.Tomita
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A preparation with bounded product of norm and approximation
error has bounded quarter vector. Test its density against its
modular reflection to obtain a quadratic inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Match

open Filter Real Set
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply expect_star_mul)
open Quarter (Pairs test)
open Cap.Row (self)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : VonNeumannAlgebra H} {Ω x a z : H} {Y : H →L[ℂ] H} {F : H → ℝ}
    {C k R : ℝ} {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}

theorem mirror_square (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (hy : Y ∈ B.commutant) :
    ∃ A ∈ B, ‖A‖ ≤ ‖Y‖ ∧ test u v (star A*A) (π/2) = Gap.start u v Y := by
  let J := modularConjugation (standard u v)
  have hp : J.push Y ∈ B :=
    J.mem_image.mp ((show J.image B = B.commutant from conjugation_image u v).symm ▸ hy)
  refine ⟨_,hp,J.push_norm_le _,?_⟩
  let X : self B := ⟨star (J.push Y)*J.push Y,mul_mem (star_mem hp) hp,by simp⟩
  obtain ⟨L,hL,he⟩ := Pass.change_side u v
    (by rwa [VonNeumannAlgebra.commutant_commutant]) X
  have hl : L.val Ω = (star Y*Y) Ω := by
    rw [hL]
    change J.act ((star (J.push Y)*J.push Y) Ω) = _
    rw [← J.push_star,← J.push_mul,J.push_apply,J.twice,
      show J.act Ω = Ω from modularConjugation_vacuum u v]
  have hd : Cyclic B.commutant.commutant Ω := by rwa [VonNeumannAlgebra.commutant_commutant]
  let W : self B.commutant := ⟨star Y*Y,mul_mem (star_mem hy) hy,by simp⟩
  have hh := Row.quarter_reach v hd L
  rw [hl] at hh
  exact he.symm.trans (Scalar.unique
    (V := fun t => (unitary (standard v hd) t).toLinearIsometry)
    (fun _ => motion_zero ..) (half_pos pi_pos) hh (Row.quarter_reach v hd W))

theorem square (h : Pairs u v x a 1) (hy : Y ∈ B.commutant) :
    ∃ A ∈ B, ‖A‖ ≤ ‖Y‖ ∧ ‖A (Y Ω)‖ = ‖Gap.start u v Y‖ ∧
      ‖A x‖^2 ≤ ‖Gap.start u v Y‖ * ‖a‖ := by
  obtain ⟨A,hA,hn,he⟩ := mirror_square u v hy
  have hm := mul_mem (star_mem hA) hA
  have h₁ := Gap.pairing u v hy _ hm
  have h₂ := h _ hm
  rw [he,Complex.ofReal_one,one_mul,expect_star_mul] at h₁ h₂
  refine ⟨A,hA,hn,?_,?_⟩
  · have hh := (inner_self_eq_norm_sq (𝕜 := ℂ) (A (Y Ω))).symm.trans
      ((congrArg Complex.re h₁).trans (inner_self_eq_norm_sq (𝕜 := ℂ) _))
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm.trans_le
    ((congrArg Complex.re h₂).trans_le ((Complex.re_le_norm _).trans (norm_inner_le_norm ..)))

theorem bound (h : Pairs u v x a 1) (hy : Y ∈ B.commutant) (he : ‖Y‖ * ‖x-Y Ω‖ ≤ C) :
    ‖Gap.start u v Y‖ ≤ ‖a‖ + 2*C := by
  obtain ⟨A,_,hn,hm,h₁⟩ := square h hy
  have hv := (A.le_of_opNorm_le hn (x-Y Ω)).trans he
  rw [map_sub,norm_sub_rev] at hv
  have hh := norm_le_norm_sub_add (A (Y Ω)) (A x)
  rw [hm] at hh
  linarith only [hv,hh,show 2*‖A x‖ ≤ ‖Gap.start u v Y‖ + ‖a‖ from
    le_of_sq_le_sq (by linarith only [h₁,sq_nonneg (‖Gap.start u v Y‖-‖a‖)])
      (add_nonneg (norm_nonneg _) (norm_nonneg _))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Match
end
