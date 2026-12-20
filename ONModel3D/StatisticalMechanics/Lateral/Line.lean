module

public import ONModel3D.Definition
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Real.Sqrt

/-! Square summability and decay along the axis transverse to the two
periods, ising-ii/lateral.md, lines 14–30 and os/vector/surface.md, lines 90–96. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open Filter
open scoped Topology

variable {F : Site → ℝ} {a b : Site} {C : ℝ}
    (h : ∀ J : Finset Site, (∀ x ∈ J, ∀ y ∈ J, ∀ p q : ℤ,
      p • a + q • b + x = y → x = y) → (∑ x ∈ J, F x ^ 2) ≤ C)
    {k : Fin 3} (ha : a k = 0) (hb : b k = 0)

include h ha hb

theorem sum_sq_le_of_injective_height (f : ℤ → Site)
    (hf : Function.Injective (fun i => f i k)) (I : Finset ℤ) :
    (∑ i ∈ I, F (f i) ^ 2) ≤ C := by
  have hi : Function.Injective f := fun _ _ he => hf (congrFun he k)
  have hd : ∀ x ∈ I.image f, ∀ y ∈ I.image f, ∀ p q : ℤ,
      p • a + q • b + x = y → x = y := by
    intro x hx y hy p q he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    apply congrArg f
    apply hf
    simpa [ha, hb] using congrFun he k
  simpa only [Finset.sum_image hi.injOn] using h (I.image f) hd

private theorem finite_line (x : Site) (I : Finset ℤ) :
    (∑ z ∈ I, F (Pi.single k z + x) ^ 2) ≤ C := by
  refine sum_sq_le_of_injective_height h ha hb (fun z => Pi.single k z + x) ?_ I
  intro i j he
  simpa using he

theorem summable_line (x : Site) :
    Summable (fun z : ℤ => F (Pi.single k z + x) ^ 2) :=
  summable_of_sum_le (fun _ => sq_nonneg _) (finite_line h ha hb x)

theorem tsum_sq_line_le (x : Site) :
    (∑' z : ℤ, F (Pi.single k z + x) ^ 2) ≤ C :=
  (summable_line h ha hb x).tsum_le_of_sum_le (finite_line h ha hb x)

theorem tendsto_line (x : Site) :
    Tendsto (fun z : ℤ => F (Pi.single k z + x)) cofinite (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
    (summable_line h ha hb x).tendsto_cofinite_zero.sqrt

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
