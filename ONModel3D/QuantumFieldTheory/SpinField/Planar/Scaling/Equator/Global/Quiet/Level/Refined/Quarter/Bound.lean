module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Align.Contraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Mix.Value
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Align.Distance
public import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A square moment on positive effects bounds the failure of
domination by a multiple of the reference state. The bound is in
the norm of the predual, with the mass difference kept explicit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Quarter

open ContinuousLinearMap
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply expect_star_mul)
open Read.Align (Close start start_norm contract)
open scoped ComplexOrder InnerProductSpace

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra H} {Ω x y : H} {Y W : H →L[ℂ] H} {t ε : ℝ}

open Read.Mix (expect_smul)
variable {R C δ : ℝ}

open Read.Align (part part_self real_part phase)
open Complex (ofReal_re ofReal_pow re_ofReal_mul)

def Square (M : VonNeumannAlgebra H) (Ω x : H) (C : ℝ) : Prop :=
  ∀ a ∈ M, 0 ≤ a → ‖a‖ ≤ 2 → (expect x a).re ^ 2 ≤ C^2 * (expect Ω a).re

theorem Square.effect (h : Square M Ω x C) (hε : 0 < ε) (hC : C^2 ≤ 4*ε*R^2)
    (ha : Y ∈ M) (hb : 0 ≤ Y) (hh : ‖Y‖ ≤ 2) :
    (expect x Y).re ≤ R^2 * (expect Ω Y).re + ε := by
  have hv : 0 ≤ (expect Ω Y).re := by
    rw [expect_apply,← inner_conj_symm,Complex.conj_re]
    exact ((isPositive_iff_complex Y).mp (nonneg_iff_isPositive.mp hb) Ω).2
  have hp := (h Y ha hb hh).trans (mul_le_mul_of_nonneg_right hC hv)
  apply (mul_le_mul_iff_right₀ hε).mp
  linarith only [hp,sq_nonneg ((expect x Y).re-2*ε)]

private theorem shifted (Y : H →L[ℂ] H) (hY : ‖Y‖ ≤ 1) :
    0 ≤ 1 + part Y := by
  rw [nonneg_iff_isPositive,isPositive_iff']
  have hs : IsSelfAdjoint (1+part Y) := by rw [IsSelfAdjoint,star_add,star_one,(part_self Y).star_eq]
  refine ⟨hs,fun z => ?_⟩
  have hr : (expect z (1+part Y)).re = ‖z‖^2+(expect z Y).re := by
    rw [map_add,Complex.add_re,real_part,expect_apply,one_apply_eq_self,show (⟪z,z⟫_ℂ).re = ‖z‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) z]
  have hn : ‖expect z Y‖ ≤ ‖z‖^2 := by
    rw [expect_apply,sq]
    exact (norm_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_left ((Y.le_of_opNorm_le hY z).trans_eq (one_mul _)) (norm_nonneg _))
  have hh : 0 ≤ (expect z (1+part Y)).re := by
    linarith only [hr,hn,(abs_le.mp (Complex.abs_re_le_norm (expect z Y))).1]
  have he : star (expect z (1+part Y)) = expect z (1+part Y) := by
    rw [← UniqueCFT.Entropy.PulseWord.Algebra.expect_star,hs.star_eq]
  rw [← inner_conj_symm]
  change 0 ≤ star (expect z (1+part Y))
  rw [he]
  exact Complex.nonneg_iff.mpr ⟨hh,(Complex.conj_eq_iff_im.mp he).symm⟩

variable [Nontrivial H]

private theorem part_le (hY : ‖Y‖ ≤ 1) : ‖1 + part Y‖ ≤ 2 := by
  refine (norm_add_le ..).trans ?_
  rw [CStarRing.norm_one,part,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by norm_num)]
  have hh := norm_add_le Y (star Y)
  rw [norm_star] at hh
  linarith only [hh,hY]

theorem Square.close (h : Square M Ω x C) (hx : ‖x‖ = 1) (hΩ : ‖Ω‖ = 1)
    (hε : 0 < ε) (hC : C^2 ≤ 4*ε*R^2) :
    Close M x ((R:ℂ) • Ω) (R^2 - 1 + ε) := by
  intro a ha hn
  obtain ⟨d,hd,he⟩ := phase (expect x a - expect ((R:ℂ) • Ω) a)
  let b := d • a
  have hb : b ∈ M := M.toStarSubalgebra.smul_mem ha _
  have hb' : ‖b‖ ≤ 1 := by rw [show b = d • a from rfl,norm_smul,hd,one_mul]; exact hn
  have hi : 1 + part b ∈ M := add_mem (one_mem _)
    (M.toStarSubalgebra.smul_mem (add_mem hb (star_mem hb)) _)
  have hl := h.effect hε hC hi (shifted b hb') (part_le hb')
  have hv (z : H) : (expect z (1+part b)).re = ‖z‖^2+(expect z b).re := by
    rw [map_add,Complex.add_re,real_part,expect_apply,one_apply_eq_self,show (⟪z,z⟫_ℂ).re = ‖z‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) z]
  rw [hv,hv,hx,hΩ,one_pow] at hl
  have hz : expect x b - expect ((R:ℂ) • Ω) b =
      (‖expect x a - expect ((R:ℂ) • Ω) a‖:ℂ) := by
    rw [show b = d • a from rfl,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_sub]
    exact he
  have ht := congrArg Complex.re hz
  rw [Complex.sub_re,expect_smul,← ofReal_pow,re_ofReal_mul,ofReal_re] at ht
  linarith only [hl,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Quarter
