module

public import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extracting a zero in a right half-plane

A real positive center defines a conformal disk coordinate. In that
coordinate a bounded function vanishing at the center has a bounded
divided difference, including at the center itself.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Blaschke

open Filter Metric
open scoped Topology

def half : Set ℂ := {z | 0 < z.re}

def factor (x : ℝ) (z : ℂ) : ℂ := (z - x) / (z + x)

private def chart (x : ℝ) (w : ℂ) : ℂ := x * (1 + w) / (1 - w)

variable {x : ℝ} {z w : ℂ}

theorem real_mem (hx : 0 < x) : (x : ℂ) ∈ half := hx

private theorem add_ne (hx : 0 < x) (hz : z ∈ half) : z + (x : ℂ) ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at he
  exact (add_pos (show 0 < z.re from hz) hx).ne' he

private theorem one_sub_ne (hw : w ∈ ball (0 : ℂ) 1) : 1 - w ≠ 0 := by
  apply sub_ne_zero.mpr
  rintro rfl
  simp at hw

theorem factor_holo (hx : 0 < x) : DifferentiableOn ℂ (factor x) half :=
  (differentiableOn_id.sub_const (x : ℂ)).div (differentiableOn_id.add_const (x : ℂ))
    (fun _ hz => add_ne hx hz)

theorem factor_zero (x : ℝ) : factor x x = 0 := by simp [factor]

theorem factor_ne_zero {y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : y ≠ x) :
    factor x y ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr (Complex.ofReal_injective.ne hne)) (add_ne hx (real_mem hy))

theorem factor_lt_one (hx : 0 < x) (hz : z ∈ half) : ‖factor x z‖ < 1 := by
  rw [factor, norm_div, div_lt_one (norm_pos_iff.mpr (add_ne hx hz))]
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.add_im,
    Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
  linarith only [mul_pos hx (show 0 < z.re from hz)]

private theorem chart_holo (x : ℝ) : DifferentiableOn ℂ (chart x) (ball (0 : ℂ) 1) :=
  ((differentiableOn_id.const_add 1).const_mul (x : ℂ)).div
    (differentiableOn_id.const_sub 1) (fun _ hw => one_sub_ne hw)

private theorem chart_mem (hx : 0 < x) (hw : w ∈ ball (0 : ℂ) 1) : chart x w ∈ half := by
  have hd := Complex.normSq_pos.mpr (one_sub_ne hw)
  have hs : Complex.normSq w < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    simpa using pow_lt_pow_left₀ (mem_ball_zero_iff.mp hw) (norm_nonneg _) (by decide : 2 ≠ 0)
  change 0 < (chart x w).re
  rw [chart, Complex.div_re, ← add_div]
  refine div_pos ?_ hd
  rw [Complex.normSq_apply] at hs
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
    Complex.one_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_im]
  linarith only [mul_pos hx (sub_pos.mpr hs)]

private theorem chart_factor (hx : 0 < x) (hz : z ∈ half) : chart x (factor x z) = z := by
  have hn := add_ne hx hz
  have hs := one_sub_ne (mem_ball_zero_iff.mpr (factor_lt_one hx hz))
  rw [chart, div_eq_iff hs, factor]
  field_simp
  ring

/-- Removing a zero preserves the same uniform bound. -/
theorem extract (hx : 0 < x) {F : ℂ → ℂ} {M : ℝ}
    (hd : DifferentiableOn ℂ F half) (hb : ∀ z ∈ half, ‖F z‖ ≤ M) (hf : F x = 0) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G half ∧ (∀ z ∈ half, ‖G z‖ ≤ M) ∧
      ∀ z ∈ half, F z = factor x z * G z := by
  let U := F ∘ chart x
  have hu : DifferentiableOn ℂ U (ball (0 : ℂ) 1) :=
    hd.comp (chart_holo _) (fun _ hw => chart_mem hx hw)
  have he : U 0 = 0 := by simp [U, chart, hf]
  have hm : Set.MapsTo U (ball 0 1) (closedBall (U 0) M) := by
    rw [he]
    exact fun w hw => mem_closedBall_zero_iff.mpr (hb _ (chart_mem hx hw))
  have hg := (Complex.differentiableOn_dslope (ball_mem_nhds (0 : ℂ)
    (by norm_num : (0 : ℝ) < 1))).mpr hu
  have hmap : Set.MapsTo (factor x) half (ball 0 1) :=
    fun _ hz => mem_ball_zero_iff.mpr (factor_lt_one hx hz)
  refine ⟨dslope U 0 ∘ factor x, hg.comp (factor_holo hx) hmap, ?_, ?_⟩
  · intro z hz
    simpa only [Function.comp_apply, div_one] using
      Complex.norm_dslope_le_div_of_mapsTo_ball hu hm (hmap hz)
  · intro z hz
    have ht := sub_smul_dslope_of_zero he (factor x z)
    rw [sub_zero, smul_eq_mul, show U (factor x z) = F z by
      rw [show U = F ∘ chart x from rfl, Function.comp_apply, chart_factor hx hz]] at ht
    exact ht.symm

theorem factor_real (hx : 0 < x) {s : ℝ} (hs : 0 < s) :
    ‖factor x s‖ = |s - x| / (s + x) := by
  rw [factor, norm_div, ← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (add_pos hs hx)]

theorem factor_decay {B s : ℝ} (hs : 0 < s) (hsx : s ≤ x) (hxB : x ≤ B) :
    ‖factor x s‖ ≤ Real.exp (-(s / B)) := by
  have hx := hs.trans_le hsx
  have hB := hx.trans_le hxB
  rw [factor_real hx hs, abs_of_nonpos (sub_nonpos.mpr hsx)]
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [div_le_iff₀ (add_pos hs hx)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hsx hs.le, mul_le_mul_of_nonneg_left hxB hs.le]

/-- Finite Blaschke estimate for distinct positive real zeros. -/
theorem zeros (u : ℕ → ℝ) (I : Finset ℕ) {M : ℝ}
    (hu : ∀ i ∈ I, 0 < u i)
    (hi : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → u i ≠ u j)
    {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F half) (hb : ∀ z ∈ half, ‖F z‖ ≤ M)
    (hf : ∀ i ∈ I, F (u i) = 0) {z : ℂ} (hz : z ∈ half) :
    ‖F z‖ ≤ M * ∏ i ∈ I, ‖factor (u i) z‖ := by
  induction I using Finset.induction_on generalizing F with
  | empty => simpa only [Finset.prod_empty, mul_one] using hb z hz
  | @insert i I hne ih =>
    have hp := hu i (Finset.mem_insert_self _ _)
    have hx (j) (hj : j ∈ I) := hu j (Finset.mem_insert_of_mem hj)
    have hy (j) (hj : j ∈ I) (k) (hk : k ∈ I) :=
      hi j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
    obtain ⟨G, hG, hG', he⟩ := extract hp hd hb (hf i (Finset.mem_insert_self _ _))
    have hg (j) (hj : j ∈ I) : G (u j) = 0 := by
      have hji : j ≠ i := ne_of_mem_of_not_mem hj hne
      have hn := hi j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self _ _) hji
      exact (mul_eq_zero.mp ((he _ (real_mem (hx j hj))).symm.trans
        (hf j (Finset.mem_insert_of_mem hj)))).resolve_left (factor_ne_zero hp (hx j hj) hn)
    rw [he z hz, norm_mul, Finset.prod_insert hne, mul_left_comm M]
    exact mul_le_mul_of_nonneg_left (ih hx hy hG hG' hg) (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Blaschke
end
