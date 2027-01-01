module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Outside
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exterior projection contracts every finite moment of the truncated series norm. Constants may be included before raising to a power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

variable {Ω Y Z : Type} [Fintype Ω] {q : Ω → ℝ} {b : Ω → Y} {c : Ω → Z}
    {W V f g : Ω → Direction}

theorem full_mass (hq : ∀ x, 0 < q x) (b : Ω → Y) (x : Ω) :
    ∑ y, kernel univ q b x y = 1 := by
  have hm : 0 < mass univ q b x := by
    exact sum_pos (fun y _ => hq y) ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  rw [kernel_sum,inv_mul_cancel₀ hm.ne']

theorem project_norm (hq : ∀ x, 0 < q x) (b : Ω → Y) (k : ℕ) (f : Ω → Direction)
    (a : ℝ) (x : Ω) :
    a + testNorm k 1 (project univ q b f x) ≤
      ∑ y, kernel univ q b x y * (a + testNorm k 1 (f y)) := by
  simp only [mul_add,sum_add_distrib]
  rw [← sum_mul,full_mass hq,one_mul]
  refine add_le_add le_rfl ?_
  rw [project_eq]
  refine (map_sum_le_sum _ _ _).trans (sum_le_sum fun y hy => ?_)
  have hn := kernel_nonneg (s := univ) (q := q) (fun z _ => (hq z).le) b x hy
  rw [test_scale,abs_of_nonneg hn]

theorem project_moment (hq : ∀ x, 0 < q x) (b : Ω → Y) (k p : ℕ) (f : Ω → Direction)
    {a : ℝ} (ha : 0 ≤ a) :
    ∑ x, q x * (a + testNorm k 1 (project univ q b f x))^p ≤
      ∑ y, q y * (a + testNorm k 1 (f y))^p := by
  have hn : ∀ x ∈ univ, 0 ≤ q x := fun x _ => (hq x).le
  rw [← twin_right hn b (fun x => (a + testNorm k 1 (f x))^p)]
  refine sum_le_sum fun x hx => ?_
  simp only [twin,mul_assoc,← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hn x hx)
  have h := (convexOn_pow (𝕜 := ℝ) p).map_sum_le (t := univ) (w := kernel univ q b x)
    (p := fun y => a + testNorm k 1 (f y))
    (fun _ hy => kernel_nonneg hn b x hy) (full_mass hq b x)
    (fun _ _ => add_nonneg ha (apply_nonneg ..))
  exact (pow_le_pow_left₀ (add_nonneg ha (apply_nonneg ..))
    (project_norm hq b k f a x) p).trans (by simpa only [smul_eq_mul] using h)

theorem project_power (hq : ∀ x, 0 < q x) (b : Ω → Y) (k p : ℕ) (f : Ω → Direction) :
    ∑ x, q x * testNorm k 1 (project univ q b f x)^p ≤
      ∑ y, q y * testNorm k 1 (f y)^p := by
  simpa only [zero_add] using project_moment hq b k p f le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
