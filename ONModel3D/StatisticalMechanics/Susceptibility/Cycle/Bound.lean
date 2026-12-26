module

public import ONModel3D.StatisticalMechanics.Susceptibility.Cycle.Field

/-! A pointwise bound on the complex transfer kernel, exponential in the
area of the section, at any fixed field and tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Cycle

open FixedCenter.Large.Charge
open Stiffness.Slab (Plate fieldPotential)
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {M : ℕ} [NeZero M]

/-- Real exponent cost per site of one step of the tilted transfer, including
both half-potentials. -/
def cap (β h t : ℝ) := 2 * β + |h| + β * Real.cosh t

theorem inner_le (x y : Spin N) : ⟪x.val, y.val⟫_ℝ ≤ 1 := by
  simpa only [norm_eq_of_mem_sphere, one_mul] using real_inner_le_norm x.val y.val

theorem potential_le (hβ : 0 ≤ β) (i : Fin N) (h : ℝ) (s : Plate M → Spin N) :
    fieldPotential β i h M s ≤ (2 * β + |h|) * (M:ℝ)^2 := by
  have hj : ∑ e : Plate M × Fin 2, ⟪(s e.1).val, (s (sectionTarget M e)).val⟫_ℝ ≤
      (M:ℝ)^2 * 2 := by
    refine (Finset.sum_le_sum fun e _ => inner_le (s e.1) (s (sectionTarget M e))).trans_eq ?_
    simp [sq]
  have hf : h * ∑ x, (s x).val i ≤ |h| * (M:ℝ)^2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (projection_bound i s) (abs_nonneg _)
  simp only [fieldPotential, ContinuousMap.add_apply, ContinuousMap.coe_mk, sectionPotential,
    bondPotential_apply, add_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left hj hβ).trans_eq (by ring)) hf

theorem link_le (T : Turn N) (t : ℝ) (x y : Spin N) :
    (T.link t x.val y.val).re ≤ Real.cosh t := by
  have hn (s : Spin N) : ‖T.op s.val‖ ≤ 1 :=
    (T.norm_op_le _).trans_eq (norm_eq_of_mem_sphere s)
  have hi : ⟪T.op x.val, T.op y.val⟫_ℝ ≤ 1 := (real_inner_le_norm _ _).trans
    ((mul_le_mul (hn _) (hn _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hh := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr (Real.one_le_cosh t))
  rw [Turn.link, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.sub_im,
    zero_mul, mul_zero, sub_zero]
  linarith only [hh, inner_le x y]

/-- Each spin of the section pays a fixed factor at a fixed tilt. -/
theorem norm_kernel_le (hβ : 0 ≤ β) (hij : i ≠ j) (h t : ℝ) (s u : Plate M → Spin N) :
    ‖layerKernel β (fun _ => (plane hij).turn) (fun _ => t)
        (fieldPotential β i h M) (s,u)‖ ≤ Real.exp (cap β h t * (M:ℝ)^2) := by
  let T := (plane hij).turn
  let V := fieldPotential β i h M
  have hp : (∑ x, (T.link t (s x).val (u x).val).re) ≤ (M:ℝ)^2 * Real.cosh t := by
    refine (Finset.sum_le_sum fun x _ => link_le T t (s x) (u x)).trans_eq ?_
    simp [sq]
  change ‖(Real.exp (V s / 2) : ℂ) * Complex.exp (β * ∑ x, T.link (t : ℂ)
    (s x).val (u x).val) * (Real.exp (V u / 2) : ℂ)‖ ≤ _
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_exp, Complex.re_ofReal_mul, Complex.re_sum, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp]
  unfold cap V
  linarith only [mul_le_mul_of_nonneg_left hp hβ, potential_le hβ i h s, potential_le hβ i h u]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Cycle
end
