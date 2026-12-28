module

public import UniqueCFT.Analysis.Modular.Logarithm.Strip
public import UniqueCFT.Analysis.Modular.Bisognano.Vector
import Mathlib.Tactic.Linarith

/-!
# Scalar pairings on the real standard space

Testing a strip function against two real projections produces a
complex-linear functional on the ambient space. On the lower edge
this inserts the off-diagonal block of the Tomita graph projection.
On the upper edge only one real projection remains.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Scalar

open UniqueCFT.Modular ClosedSubmodule Complex
open scoped Real InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : StandardSubspace H} {v : ℝ → H} {B : ℂ → H →L[ℝ] ℂ}

/-- Only the restrictions of the real-linear functionals to the real
standard subspace occur. No holomorphic vector lift is assumed. -/
structure Data (S : StandardSubspace H) (v : ℝ → H) (B : ℂ → H →L[ℝ] ℂ) : Prop where
  hol : ∀ x ∈ S.toClosedSubmodule, DifferentiableOn ℂ (fun z => B z x) Borchers.interior
  cont : ∀ x ∈ S.toClosedSubmodule, ContinuousOn (fun z => B z x) Borchers.strip
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Borchers.strip,
    ∀ x ∈ S.toClosedSubmodule, ‖B z x‖ ≤ C * ‖x‖
  real : ∀ t, v t ∈ S.toClosedSubmodule
  lower : ∀ (t : ℝ) x, x ∈ S.toClosedSubmodule → B t x = ⟪x, v t⟫_ℂ
  upper : ∀ (t : ℝ) x, x ∈ S.toClosedSubmodule → (B (t + π * I) x).im = 0

def coordinates (S : StandardSubspace H) (L : H →L[ℝ] ℂ) : H →L[ℝ] ℂ :=
  let P := L.comp (proj S.toClosedSubmodule)
  (1/2 : ℝ) • (P - I • P.comp (I • ContinuousLinearMap.id ℝ H))

theorem coordinates_apply (L : H →L[ℝ] ℂ) (x : H) :
    coordinates S L x = (1/2 : ℝ) •
      (L (proj S.toClosedSubmodule x) - I * L (proj S.toClosedSubmodule (I • x))) := rfl

private theorem coordinates_I (L : H →L[ℝ] ℂ) (x : H) :
    coordinates S L (I • x) = I • coordinates S L x := by
  rw [coordinates_apply, coordinates_apply, ← mul_smul, I_mul_I, neg_one_smul, map_neg, map_neg,
    smul_comm I (1/2 : ℝ), smul_eq_mul, mul_sub, ← mul_assoc, I_mul_I, neg_one_mul]
  simp [mul_neg, add_comm]

def functional (S : StandardSubspace H) (L : H →L[ℝ] ℂ) : H →L[ℂ] ℂ where
  toFun := coordinates S L
  map_add' := map_add _
  map_smul' z x := by
    change coordinates S L (z • x) = z • coordinates S L x
    conv_lhs => rw [← Complex.re_add_im z]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul, map_add, map_smul, map_smul,
      coordinates_I, ← Complex.coe_smul, ← Complex.coe_smul, ← mul_smul, ← add_smul, Complex.re_add_im]
  cont := (coordinates S L).continuous

theorem functional_apply (L : H →L[ℝ] ℂ) (x : H) :
    functional S L x = (1/2 : ℝ) •
      (L (proj S.toClosedSubmodule x) - I * L (proj S.toClosedSubmodule (I • x))) := rfl

private theorem polar_proj {x : H} (hx : x ∈ S.toClosedSubmodule) :
    proj S.toClosedSubmodule.mulI (polar S x) = 0 := by
  have h := proj_eq_self.mpr (polar_mem hx)
  rw [symplComp, proj_perp] at h
  exact sub_eq_self.mp h

theorem modulus_real {x : H} (hx : x ∈ S.toClosedSubmodule) :
    modulus S x ∈ S.toClosedSubmodule := by
  rw [← flip_polar, flip_apply, polar_proj hx, sub_zero]
  exact S.toClosedSubmodule.smul_mem _ (proj_mem _ _)

theorem modulus_total (S : StandardSubspace H) (x : H) (hx : x ∈ S.toClosedSubmodule) :
    x ∈ closure (modulus S '' (S.toClosedSubmodule : Set H)) :=
  dense_image_of_selfAdjoint S.toClosedSubmodule (modulus S)
    (show IsSelfAdjoint (modulus S) from (cfc_star _ _).symm) (modulus_injective S)
    (fun _ h => modulus_real h) x hx

theorem functional_polar (L : H →L[ℝ] ℂ) {x : H} (hx : x ∈ S.toClosedSubmodule) :
    functional S L (polar S x) = L (modulus S x) := by
  rw [functional_apply, proj_I, ← flip_polar, flip_apply, polar_proj hx, smul_zero, map_zero,
    mul_zero, sub_zero, sub_zero, map_smul]

namespace Data

variable (h : Data S v B)

include h

theorem base (t : ℝ) (x : H) : functional S (B t) x = ⟪flip S x, v t⟫_ℂ := by
  rw [functional_apply, h.lower t _ (proj_mem _ _), h.lower t _ (proj_mem _ _), proj_I,
    inner_smul_left, conj_I, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul, flip_apply,
    Complex.real_smul, ← Complex.coe_smul, inner_smul_left, conj_ofReal, inner_sub_left]

theorem estimate : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Borchers.strip, ∀ x : H,
    ‖functional S (B z) x‖ ≤ C * ‖x‖ := by
  obtain ⟨C, hc, hb⟩ := h.bound
  refine ⟨C, hc, fun z hz x => ?_⟩
  have hl (y : H) : ‖B z (proj S.toClosedSubmodule y)‖ ≤ C * ‖y‖ :=
    (hb z hz _ (proj_mem _ _)).trans
      (mul_le_mul_of_nonneg_left (Submodule.norm_starProjection_apply_le _ _) hc)
  rw [functional_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num : (0 : ℝ) ≤ 1/2)).trans ?_
  have hi := hl (I • x)
  rw [norm_smul, norm_I, one_mul] at hi
  rw [norm_mul, norm_I, one_mul]
  linarith only [hi, hl x]

end Data
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Scalar
end
