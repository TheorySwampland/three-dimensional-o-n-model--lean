module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Complex.Trace
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! # Analytic lattice samples from a periodic pair of moving transfer gaps -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E]

private def evaluateTrace : (E →L[ℂ] E) →ₗ[ℂ] ℂ where
  toFun T := LinearMap.trace ℂ E T.toLinearMap
  map_add' S T := map_add (LinearMap.trace ℂ E) S.toLinearMap T.toLinearMap
  map_smul' z T := map_smul (LinearMap.trace ℂ E) z T.toLinearMap

variable (A : E →L[ℂ] E) (hp : A.IsPositive)

private theorem trace_entire (X Y : E →L[ℂ] E) (w : ℂ) (b c d : ℕ) :
    Differentiable ℂ fun z : ℂ => w * LinearMap.trace ℂ E
      (cut A hp (b+d*z) * (X * (cut A hp (c-d*z) * Y))).toLinearMap := by
  have hx : Differentiable ℂ (fun z : ℂ => cut A hp (b+d*z)) :=
    (cut_entire A hp).comp (f := fun z : ℂ => b+d*z) (by fun_prop)
  have hy : Differentiable ℂ (fun z : ℂ => cut A hp (c-d*z)) :=
    (cut_entire A hp).comp (f := fun z : ℂ => c-d*z) (by fun_prop)
  apply Differentiable.const_mul
  exact (evaluateTrace (E := E)).toContinuousLinearMap.differentiable.comp
    (hx.mul ((differentiable_const X).mul (hy.mul (differentiable_const Y))))

private theorem trace_pair_bound (hA : ‖A‖ ≤ 1) (X Y : E →L[ℂ] E) (w : ℂ)
    {r : ℕ} {z u : ℂ} (hz : r ≤ z.re) (hu : 0 ≤ u.re) :
    ‖w * LinearMap.trace ℂ E (cut A hp z * (X * (cut A hp u * Y))).toLinearMap‖ ≤
      ‖w‖ * ((LinearMap.trace ℂ E (A^r).toLinearMap).re * (‖X‖ * ‖Y‖)) := by
  have ht : 0 ≤ (LinearMap.trace ℂ E (A^r).toLinearMap).re := by
    rw [trace_pow_re A hp]
    exact Finset.sum_nonneg fun j _ => pow_nonneg (eigenvalue_mem A hp hA j).1 _
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((cut_trace_bound A hp hA hz _).trans ?_) (norm_nonneg _)
  refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) ht
  exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (cut_bound A hp hA hu))) (norm_nonneg _)

include hp in
/-- Two moving gaps with fixed end blocks. The second block may include
the translation that closes a skew period. -/
theorem samples_of_trace (hA : ‖A‖ ≤ 1) (X Y : E →L[ℂ] E) (w : ℂ)
    (b c d r : ℕ) {n : ℕ} {B q R : ℝ} (hR : 0 < R) (hn : n ≤ q*R)
    (hb : r + d*R ≤ b) (hc : d*R ≤ c)
    (hB : ‖w‖ * ((LinearMap.trace ℂ E (A^r).toLinearMap).re * (‖X‖ * ‖Y‖)) ≤ B)
    {f : ℤ → ℂ} (hf : ∀ j : ℤ, j.natAbs ≤ n → ∃ k l : ℕ, 0 < k ∧ 0 < l ∧
      (k:ℤ) = b+d*j ∧ (l:ℤ) = c-d*j ∧
      f j = w * LinearMap.trace ℂ E (A^k * (X * (A^l * Y))).toLinearMap) :
    Samples n B q f := by
  refine ⟨R,_,hR,hn,(trace_entire A hp X Y w b c d).diffContOnCl,?_,?_⟩
  · intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have h := Complex.abs_re_le_norm z
    rw [hz, abs_le] at h
    refine (trace_pair_bound A hp hA X Y w (r := r) ?_ ?_).trans hB
    · simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        zero_mul, sub_zero]
      linarith only [hb,mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg (α := ℝ) d)]
    · simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        zero_mul, sub_zero]
      exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _)).trans hc)
  · intro j hj
    obtain ⟨k,l,hk,hl,he,hg,hf'⟩ := hf j hj
    have hk' : (k:ℂ) = b+d*(j:ℂ) := by exact_mod_cast he
    have hl' : (l:ℂ) = c-d*(j:ℂ) := by exact_mod_cast hg
    rw [← hk', ← hl', cut_nat A hp hk, cut_nat A hp hl, hf']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab
end
