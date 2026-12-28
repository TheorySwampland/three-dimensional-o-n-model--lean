module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Degree.Average

/-! # A convex cost with quadratic core and linear growth -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree

/-- Linear continuation of the square outside the unit interval. -/
def clip (x : ℝ) := max (-1 : ℝ) (min 1 x)
def cost (x : ℝ) := 2 * clip x * x - (clip x)^2

theorem abs_clip (x : ℝ) : |clip x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem cost_eq {x : ℝ} (hx : |x| ≤ 1) : cost x = x^2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  rw [cost, clip, min_eq_right hu, max_eq_right hl]
  ring

theorem cost_bound (x : ℝ) {u : ℝ} (h : |u| ≤ 1) : 2*u*x-u^2 ≤ cost x := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  by_cases h₁ : x ≤ -1
  · rw [cost, clip, min_eq_right (show x ≤ 1 by linarith), max_eq_left h₁]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) (sub_nonpos.mpr h₁),
      sq_nonneg (u+1)]
  by_cases h₂ : 1 ≤ x
  · rw [cost, clip, min_eq_left h₂, max_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h₂), sq_nonneg (u-1)]
  rw [cost_eq (abs_le.mpr ⟨(not_le.mp h₁).le,(not_le.mp h₂).le⟩)]
  nlinarith [sq_nonneg (u-x)]

theorem cost_nonneg (x : ℝ) : 0 ≤ cost x := by
  simpa using cost_bound x (u := 0) (by norm_num)

theorem cost_le (x : ℝ) : cost x ≤ 2 * |x| := by
  have h := mul_le_mul_of_nonneg_right (abs_clip x) (abs_nonneg x)
  rw [← abs_mul, one_mul] at h
  unfold cost
  nlinarith [le_trans (le_abs_self _) h, sq_nonneg (clip x)]

theorem cost_mid (x y : ℝ) : cost ((x+y)/2) ≤ (cost x + cost y)/2 := by
  rw [cost]
  have h := abs_clip ((x+y)/2)
  linarith only [cost_bound x h, cost_bound y h]

def gap (d : Node) (f : Field) (z : Node) : ℝ := mix d (cost ∘ f) z - cost (mix d f z)

theorem gap_nonneg (d : Node) (f : Field) (z : Node) : 0 ≤ gap d f z :=
  sub_nonneg.mpr (cost_mid _ _)

theorem gap_eq {d z : Node} {f : Field} (h₁ : |f z| ≤ 1) (h₂ : |f (z+d)| ≤ 1) :
    gap d f z = (diff d f z)^2 / 4 := by
  have hm : |(f z + f (z+d)) / 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_add_le (f z) (f (z+d))]
  simp only [gap, mix, Function.comp_apply, cost_eq h₁, cost_eq h₂, cost_eq hm, diff]
  ring

open Finset

theorem sum_cost_mix_le (f : Field) (z d : Node) {m l : ℕ}
    (hx : m + d.1 ≤ l) (hy : m + d.2 ≤ l) :
    ∑ w ∈ square z m, cost (mix d f w) ≤ ∑ w ∈ square z l, cost (f w) :=
  (sum_le_sum fun w _ => cost_mid (f w) (f (w+d))).trans
    (sum_mix_le (cost ∘ f) (fun _ => cost_nonneg _) z d hx hy)

theorem sum_along_gap_le (f : Field) (z d e : Node) {m l h : ℕ}
    (hd : d.1 ≤ h ∧ d.2 ≤ h) (he : e.1 ≤ h ∧ e.2 ≤ h) (hl : m + 4*h ≤ l) :
    (∑ w ∈ square z m, cost (along d e f w)) + (∑ w ∈ square z m, gap e f w) ≤
      ∑ w ∈ square z l, cost (f w) := by
  have h₁ := sum_cost_mix_le (mix d (mix d (mix e f))) z d
    (m := m) (l := m+h) (by omega) (by omega)
  have h₂ := sum_cost_mix_le (mix d (mix e f)) z d
    (m := m+h) (l := m+2*h) (by omega) (by omega)
  have h₃ := sum_cost_mix_le (mix e f) z d
    (m := m+2*h) (l := m+3*h) (by omega) (by omega)
  have h₄ := sum_le_sum_of_subset_of_nonneg
    (square_mono z (show m ≤ m+3*h by omega)) (f := gap e f)
    (fun w _ _ => gap_nonneg _ _ _)
  refine (add_le_add (h₁.trans (h₂.trans h₃)) h₄).trans ?_
  rw [← sum_add_distrib]
  simp only [gap, add_sub_cancel]
  exact sum_mix_le (cost ∘ f) (fun _ => cost_nonneg _) z e (by omega) (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree
end
