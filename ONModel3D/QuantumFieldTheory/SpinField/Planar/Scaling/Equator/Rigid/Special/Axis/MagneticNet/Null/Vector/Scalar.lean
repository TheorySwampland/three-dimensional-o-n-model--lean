module

public import UniqueCFT.Conformal.Domain.Tube
import UniqueCFT.Conformal.Modular.Inclusion.AxisUnique
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Uniqueness of scalar continuation preserves sesquilinearity. Riesz
representation realizes the continued matrix coefficients by contractions. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null

open UniqueCFT.Diamond.Domain (UpperBound)
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem scalar_unique {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hg : DifferentiableOn ℂ g {z : ℂ | 0 < z.im})
    (hfc : ContinuousOn f {z : ℂ | 0 ≤ z.im})
    (hgc : ContinuousOn g {z : ℂ | 0 ≤ z.im})
    (he : ∀ t : ℝ, f t = g t) {z : ℂ} (hz : 0 ≤ z.im) : f z = g z := by
  rcases eq_or_lt_of_le hz with hzero | hpos
  · rw [← show (z.re : ℂ) = z from Complex.ext rfl hzero, he]
  · exact UniqueCFT.Modular.Inclusion.unique_on_ray (b := 0) hf hg
      (fun t _ => hfc t (by simp)) (fun t _ => hgc t (by simp)) (fun t _ => he t) hpos

/-- A choice of continued scalar coefficients agreeing with a linear
operator on the boundary determines a contraction at each point above it. -/
theorem scalar_realization (V : ℝ → H →L[ℂ] H) (f : H → H → ℂ → ℂ)
    (hf : ∀ x y, UpperBound (f x y) (‖x‖ * ‖y‖))
    (he : ∀ x y (t : ℝ), f x y t = ⟪x, V t y⟫_ℂ) :
    ∃ U : ℂ → H →L[ℂ] H, (∀ z, 0 ≤ z.im → ∀ x y, ⟪x, U z y⟫_ℂ = f x y z) ∧
      (∀ z, 0 ≤ z.im → ∀ y, ‖U z y‖ ≤ ‖y‖) ∧ ∀ t : ℝ, U t = V t := by
  have hla (z : ℂ) (hz : 0 ≤ z.im) (x x' y : H) :
      f (x + x') y z = f x y z + f x' y z :=
    scalar_unique (hf _ _).hol ((hf _ _).hol.add (hf _ _).hol)
      (hf _ _).cont ((hf _ _).cont.add (hf _ _).cont)
      (fun t => by simp only [he, inner_add_left, Pi.add_apply]) hz
  have hls (z : ℂ) (hz : 0 ≤ z.im) (a : ℂ) (x y : H) :
      f (a • x) y z = conj a * f x y z :=
    scalar_unique (hf _ _).hol ((hf _ _).hol.const_mul _)
      (hf _ _).cont ((hf _ _).cont.const_mul _)
      (fun t => by simp only [he, inner_smul_left]) hz
  have hra (z : ℂ) (hz : 0 ≤ z.im) (x y y' : H) :
      f x (y + y') z = f x y z + f x y' z :=
    scalar_unique (hf _ _).hol ((hf _ _).hol.add (hf _ _).hol)
      (hf _ _).cont ((hf _ _).cont.add (hf _ _).cont)
      (fun t => by simp only [he, map_add, inner_add_right, Pi.add_apply]) hz
  have hrs (z : ℂ) (hz : 0 ≤ z.im) (a : ℂ) (x y : H) :
      f x (a • y) z = a * f x y z :=
    scalar_unique (hf _ _).hol ((hf _ _).hol.const_mul _)
      (hf _ _).cont ((hf _ _).cont.const_mul _)
      (fun t => by simp only [he, map_smul, inner_smul_right]) hz
  let dual (z : ℂ) (hz : 0 ≤ z.im) (y : H) : H →ₗ[ℂ] ℂ :=
    { toFun := fun x => conj (f x y z)
      map_add' := fun x x' => by rw [hla z hz, map_add]
      map_smul' := fun a x => by rw [hls z hz, map_mul, starRingEnd_self_apply]; rfl }
  let A (z : ℂ) (hz : 0 ≤ z.im) (y : H) : H :=
    (InnerProductSpace.toDual ℂ H).symm ((dual z hz y).mkContinuous ‖y‖ (by
      intro x
      change ‖conj (f x y z)‖ ≤ _
      rw [Complex.norm_conj, mul_comm]
      exact (hf x y).bound z hz))
  have hA (z : ℂ) (hz : 0 ≤ z.im) (x y : H) : ⟪x, A z hz y⟫_ℂ = f x y z := by
    rw [← inner_conj_symm]
    dsimp only [A]
    rw [InnerProductSpace.toDual_symm_apply]
    change conj (conj (f x y z)) = _
    exact starRingEnd_self_apply _
  have hnorm (z : ℂ) (hz : 0 ≤ z.im) (y : H) : ‖A z hz y‖ ≤ ‖y‖ := by
    have hb := (hf (A z hz y) y).bound z hz
    rw [← hA z hz, inner_self_eq_norm_sq_to_K] at hb
    change ‖((‖A z hz y‖ : ℝ) : ℂ) ^ 2‖ ≤ _ at hb
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hb
    by_contra! hp
    have hpos := (norm_nonneg y).trans_lt hp
    nlinarith [mul_pos hpos (sub_pos.mpr hp)]
  let B (z : ℂ) (hz : 0 ≤ z.im) : H →ₗ[ℂ] H :=
    { toFun := A z hz
      map_add' := fun y y' => ext_inner_left ℂ fun x => by
        change ⟪x, A z hz (y + y')⟫_ℂ = ⟪x, A z hz y + A z hz y'⟫_ℂ
        rw [inner_add_right, hA z hz, hA z hz, hA z hz, hra z hz]
      map_smul' := fun a y => ext_inner_left ℂ fun x => by
        change ⟪x, A z hz (a • y)⟫_ℂ = ⟪x, a • A z hz y⟫_ℂ
        rw [inner_smul_right, hA z hz, hA z hz, hrs z hz] }
  let U (z : ℂ) : H →L[ℂ] H :=
    if hz : 0 ≤ z.im then (B z hz).mkContinuous 1 (by
      intro y
      change ‖A z hz y‖ ≤ 1 * ‖y‖
      simpa only [one_mul] using hnorm z hz y) else 0
  have hU (z : ℂ) (hz : 0 ≤ z.im) (y : H) : U z y = A z hz y := by
    simp only [U, dite_eq_left hz]
    rfl
  refine ⟨U, fun z hz x y => ?_, fun z hz y => ?_, fun t => ?_⟩
  · rw [hU z hz, hA z hz]
  · rw [hU z hz]
    exact hnorm z hz y
  · apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    have ht : 0 ≤ (t : ℂ).im := by simp
    rw [hU (t : ℂ) ht, hA (t : ℂ) ht, he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null
