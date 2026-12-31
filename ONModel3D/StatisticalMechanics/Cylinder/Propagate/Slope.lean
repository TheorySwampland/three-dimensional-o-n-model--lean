module

public import ONModel3D.StatisticalMechanics.Cylinder.Propagate.Equation
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Secant
import Mathlib.Tactic

/-! The weighted difference of the zero mode and another transverse
mode changes slowly in the last factor-four interval. All errors here
are at a single finite width. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Propagate

open Set

variable {f g : ℝ → ℝ} {z v u t T E B x : ℝ}

theorem gap_slope (ht : 0 < t) (hu : 1/2 ≤ u) (h₀ : f t = u/t)
    (hf : HasDerivAt f v t) (hg : HasDerivAt g z t)
    (he : |u*v + (f t)^2| ≤ E) (he' : |u*z + (g t)^2| ≤ E)
    (hb : |t^2 * (f t - g t)| ≤ B) :
    ∃ a, HasDerivAt (fun s => s^2 * (f s - g s)) a t ∧
      |a| ≤ 2 * B^2 / t^2 + 4 * t^2 * E := by
  have hp : 0 < u := by linarith
  let x := t^2 * (f t - g t)
  let y := u*v + (f t)^2 - (u*z + (g t)^2)
  have hy : |y| ≤ 2*E := (abs_sub ..).trans ((add_le_add he he').trans_eq (two_mul E).symm)
  have hx : x^2 ≤ B^2 := (sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2)
  refine ⟨x^2/(t^2*u) + t^2/u*y,(weighted_slope hf hg).congr_deriv ?_,?_⟩
  · unfold x y
    rw [h₀]
    field_simp
    ring
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (by positivity : 0 ≤ x^2/(t^2*u)),← div_div]
    rw [div_le_iff₀ hp, div_mul_eq_mul_div]
    have hB : B^2 ≤ 2 * B^2 * u := by nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg B)]
    exact div_le_div_of_nonneg_right (hx.trans hB) (by positivity)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ t^2/u)]
  have hl : t^2/u ≤ 2*t^2 := by
    rw [div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg t)]
  exact (mul_le_mul hl hy (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem gap_change (hT : 0 < T) (hx : x ∈ Icc (T/4) T) (he : 0 ≤ E)
    (h : ∀ t ∈ Icc (T/4) T, ∃ a, HasDerivAt f a t ∧
      |a| ≤ 2 * B^2 / t^2 + 4 * t^2 * E) :
    |f T - f x| ≤ 32 * B^2 / T + 4 * T^3 * E := by
  rcases hx.2.eq_or_lt with rfl|hlt
  · simp only [sub_self,abs_zero]
    positivity
  choose v hv hb using h
  have hs := Icc_subset_Icc hx.1 (le_refl T)
  obtain ⟨y,hy,hy'⟩ := Shape.secant (x := x) (y := T)
    (g := deriv f) (fun t ht => (hv t (hs ht)).differentiableAt.hasDerivAt) hlt
  have hy₀ : y ∈ Icc (T/4) T := hs (Ioo_subset_Icc_self hy)
  have hm : 0 < T/4 := by positivity
  rw [hy',(hv y hy₀).deriv]
  have hd : |v y hy₀| ≤ 2 * B^2 / (T/4)^2 + 4 * T^2 * E :=
    (hb y hy₀).trans (add_le_add
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hm.le hy₀.1 _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hm.le.trans hy₀.1) hy₀.2 _) (by norm_num)) he))
  refine (mul_le_mul hd (sub_le_self T (hm.le.trans hx.1)) (sub_nonneg.mpr hlt.le)
    (by positivity)).trans_eq ?_
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Propagate
