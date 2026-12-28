module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Mobius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Four
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! Embed the radial complex plane in the spatial coordinate space of
the magnetic kernel. A reciprocal followed by a complex affine map
is a spherical inversion followed by a real orthogonal similarity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Mobius

open QFTInfra.Foundation Critical Matrix
open scoped ComplexConjugate

/-- The first two Cartesian coordinates of the three-dimensional field. -/
def point (z : ℂ) : Point 2 := ![z.re, z.im, 0]

theorem point_injective : Function.Injective point := by
  intro z w h
  exact Complex.ext (congrFun h 0) (congrFun h 1)

@[simp] theorem point_zero : point 0 = 0 := by
  funext i
  fin_cases i <;> simp [point]

theorem point_add (z w : ℂ) : point (z + w) = point z + point w := by
  funext i
  fin_cases i <;> simp [point]

theorem point_radius (z : ℂ) : Interaction.radius (point z) = ‖z‖ := by
  rw [Interaction.radius, ← Real.sqrt_sq (norm_nonneg z), Complex.sq_norm, Complex.normSq_apply]
  simp [point, Fin.sum_univ_succ, sq]

theorem point_inverse (z : ℂ) :
    (Interaction.radius (point z) ^ 2)⁻¹ • point z = point (conj (z⁻¹)) := by
  rw [point_radius, Complex.sq_norm]
  funext i
  fin_cases i <;> simp [point, Complex.inv_re, Complex.inv_im, div_eq_inv_mul]

/-- Multiplication by a unit complex number after reflection in the real axis. -/
def orthogonal (u : ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![u.re, u.im, 0; u.im, -u.re, 0; 0, 0, 1]

theorem orthogonal_unit {u : ℂ} (hu : ‖u‖ = 1) :
    (orthogonal u).transpose * orthogonal u = 1 := by
  have h : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu, one_pow]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [orthogonal, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ, h] <;> linarith

theorem orthogonal_point (u z : ℂ) :
    (orthogonal u).mulVec (point (conj z)) = point (u * z) := by
  funext i
  fin_cases i <;> simp [point, orthogonal, mulVec, dotProduct, Fin.sum_univ_succ,
    Complex.mul_re, Complex.mul_im] <;> ring

private theorem reciprocal_similarity {a : ℂ} (ha : a ≠ 0) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Q.transpose * Q = 1 ∧
      ∀ z : ℂ, ‖a‖ • Q.mulVec (point (conj (z⁻¹))) = point (a / z) := by
  have hp := norm_pos_iff.mpr ha
  let u := a / (‖a‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    rw [show u = a / (‖a‖ : ℂ) from rfl, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hp, div_self hp.ne']
  refine ⟨orthogonal u, orthogonal_unit hu, fun z => ?_⟩
  rw [orthogonal_point]
  have he : (‖a‖ : ℂ) * (u * z⁻¹) = a / z := by
    rw [← mul_assoc, show u = a / (‖a‖ : ℂ) from rfl, mul_div_cancel₀ _
      (Complex.ofReal_ne_zero.mpr hp.ne'), div_eq_mul_inv]
  rw [← he]
  funext i
  fin_cases i <;> simp [point, Complex.mul_re, Complex.mul_im]

theorem kernel_translation {P : Stress.Four} {Δ : ℝ} (hc : Stress.ConformalFour P Δ)
    (l : Fin 4 → Fin 2) {q : Fin 4 → ℂ} (hi : Function.Injective q) (b : ℂ) :
    P l (fun i => point (q i + b)) = P l (point ∘ q) := by
  have h := (hc l _ (point_injective.comp hi)).1 1 (point b) 1 (by simp) zero_lt_one
  simpa only [Function.comp_def, point_add, one_mulVec, one_smul, Real.one_rpow, one_mul] using h

theorem kernel_reciprocal {P : Stress.Four} {Δ : ℝ} (hc : Stress.ConformalFour P Δ)
    (l : Fin 4 → Fin 2) {q : Fin 4 → ℂ} (hi : Function.Injective q)
    (hn : ∀ i, q i ≠ 0) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    P l (fun i => point (b + a / q i)) =
      ‖a‖ ^ (-4 * Δ) * ((∏ i, ‖q i‖ ^ (2 * Δ)) * P l (point ∘ q)) := by
  obtain ⟨Q, hQ, hmul⟩ := reciprocal_similarity ha
  have hi' : Function.Injective (fun i => point (conj (q i)⁻¹)) := by
    intro i j he
    exact hi (inv_injective (starRingEnd ℂ |>.injective (point_injective he)))
  have hs := (hc l _ hi').1 Q (point b) ‖a‖ hQ (norm_pos_iff.mpr ha)
  have hv := (hc l _ (point_injective.comp hi)).2 fun i h =>
    hn i (point_injective (h.trans point_zero.symm))
  simp only [Function.comp_apply, point_inverse] at hv
  simp only [point_radius] at hv
  simp only [hmul, ← point_add, add_comm _ b, hv] at hs
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Mobius
