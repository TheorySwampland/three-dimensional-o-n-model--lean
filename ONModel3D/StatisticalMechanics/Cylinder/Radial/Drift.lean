module

public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Step
import Mathlib.Tactic

/-! A uniform radial variance bound controls the displacement of the squared radius down to the logarithmic field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial

open MeasureTheory Finset
open scoped InnerProductSpace

theorem retreat {a b c d : ℝ} {f : ℝ → ℝ} (hd : 0 ≤ d)
    (hs : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |y-x| ≤ 1 → c ≤ f x →
      |f y - f x| ≤ d)
    (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc a b) (hx' : x-a ≤ n)
    (hf : c + n * d ≤ f x) : |f a - f x| ≤ n * d := by
  induction n generalizing x with
  | zero =>
    have : x = a := le_antisymm (by simp at hx'; linarith) hx.1
    simp [this]
  | succ n ih =>
    rw [Nat.cast_succ] at hx' hf ⊢
    let y := max a (x-1)
    have hy : y ∈ Set.Icc a b :=
      ⟨le_max_left _ _, max_le (hx.1.trans hx.2) (by linarith [hx.2])⟩
    have hy' : y-a ≤ n := sub_le_iff_le_add.mpr (max_le (by simp) (by linarith))
    have hyx : |y-x| ≤ 1 := by
      unfold y
      rw [abs_le]
      have hl := le_max_right a (x-1)
      have hu : max a (x-1) ≤ x := max_le hx.1 (by linarith)
      constructor <;> linarith
    have hh := hs x hx y hy hyx ((le_add_of_nonneg_right (by positivity)).trans hf)
    have h1 := ih y hy hy' (by linarith [(abs_le.mp hh).1])
    exact (abs_sub_le _ _ _).trans ((add_le_add h1 hh).trans_eq (by ring))

variable {N L : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] {m A H K V : ℝ}

theorem Regular.drift (ha : Regular N m A) (hA : 0 < A) (β : ℝ) (p : Site →+ T)
    (hK : 0 ≤ K) (hk : K ≤ H) (hH : H ≤ L.val)
    (hv : ∀ u ∈ Set.Icc K H, spread N β p u ≤ (V / L.val)^2)
    (hs : m^2 + Real.exp 2 * A * V^2 / L.val ≤ center N β p H) :
    |center N β p K - center N β p H| ≤ Real.exp 2 * A * V^2 / L.val := by
  have hl : 0 < (L.val : ℝ) := by exact_mod_cast L.pos
  have he : Real.exp 2 * A * V^2 / L.val =
      L.val * (Real.exp 2 * A * (V / L.val)^2) := by field_simp
  rw [he] at hs ⊢
  refine retreat (c := m^2) (f := center N β p) (by positivity) ?_ L.val H
    ⟨hk,le_rfl⟩ (by linarith) hs
  intro x hx y hy hxy hm
  have hr : m ≤ radius N β p x :=
    le_of_sq_le_sq (hm.trans_eq (radius_sq N β p x).symm) (Real.sqrt_nonneg _)
  exact (ha.step β p (hK.trans hx.1) (hK.trans hy.1) hxy hr).trans
    (mul_le_mul_of_nonneg_left (hv x hx) (by positivity))


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial
end
