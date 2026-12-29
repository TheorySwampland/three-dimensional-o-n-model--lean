module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Walk
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Compare the actual response along a lattice path with its linear
part. A single error tolerance controls every visited grid edge. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk

open Filter
open scoped Topology

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem linear_step (z : I → ℤ) (v : I → ℝ) (i : I) :
    (∑ j, (Function.update z i (z i+1) j : ℝ) * v j) -
      (∑ j, (z j:ℝ) * v j) = v i := by
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Function.update_self,Int.cast_add,Int.cast_one]
    ring
  intro j _ hj
  rw [Function.update_of_ne hj,sub_self]

theorem secant {f : (I → ℤ) → ℝ} {a b : I → ℤ} {v : I → ℝ} {D N : ℝ} (hn : 0 < N)
    (h : ∀ z : I → ℤ, (∀ i, z i ∈ Set.uIcc (a i) (b i)) →
      ∀ i, |N * (f (Function.update z i (z i+1)) - f z) - v i| ≤ D) :
    |f b - f a - ∑ i, ((b i:ℝ)/N - (a i:ℝ)/N) * v i| ≤
      ∑ i, |(b i:ℝ)/N - (a i:ℝ)/N| * D := by
  let g (z : I → ℤ) := N * f z - ∑ i, (z i:ℝ) * v i
  have hg : |g b - g a| ≤ ∑ i, |(b i:ℝ) - a i| * D := by
    refine box (fun z hz i => ?_)
    unfold g
    rw [sub_sub_sub_comm,linear_step,← mul_sub]
    exact h z hz i
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [← abs_of_pos hn,← abs_mul,abs_of_pos hn,mul_sub,Finset.mul_sum,Finset.mul_sum]
  have he (i) : N * (((b i:ℝ)/N - (a i:ℝ)/N) * v i) =
      (b i:ℝ)*v i - (a i:ℝ)*v i := by field_simp
  have he' (i) : N * (|(b i:ℝ)/N - (a i:ℝ)/N| * D) =
      |(b i:ℝ) - a i| * D := by
    rw [← sub_div,abs_div,abs_of_pos hn]
    field_simp
  simp_rw [he,he',Finset.sum_sub_distrib]
  rw [mul_sub,← sub_sub_sub_comm]
  exact hg

variable {ι : Type*} {l : Filter ι} [l.NeBot] {N : ι → ℝ}
    {a b : ι → I → ℤ} {X : ι → (I → ℤ) → ℝ} {v x y : I → ℝ} {D A B : ℝ}

omit [DecidableEq I] [l.NeBot] in
private theorem coordinates (h : ∀ i : I, Tendsto (fun j => (b j i:ℝ)/N j - (a j i:ℝ)/N j)
    l (𝓝 (y i - x i))) (v : I → ℝ) :
    Tendsto (fun j => ∑ i, ((b j i:ℝ)/N j - (a j i:ℝ)/N j) * v i)
      l (𝓝 (∑ i, (y i - x i) * v i)) :=
  tendsto_finsetSum _ fun i _ => (h i).mul_const _

theorem secant_limit (hn : ∀ᶠ j in l, 0 < N j)
    (ha : ∀ i, Tendsto (fun j => (a j i:ℝ) / N j) l (𝓝 (x i)))
    (hb : ∀ i, Tendsto (fun j => (b j i:ℝ) / N j) l (𝓝 (y i)))
    (hA : Tendsto (fun j => X j (a j)) l (𝓝 A))
    (hB : Tendsto (fun j => X j (b j)) l (𝓝 B))
    (h : ∀ᶠ j in l, ∀ z : I → ℤ, (∀ i, z i ∈ Set.uIcc (a j i) (b j i)) →
      ∀ i, |N j * (X j (Function.update z i (z i+1)) - X j z) - v i| ≤ D) :
    |B - A - ∑ i, (y i - x i) * v i| ≤ ∑ i, |y i - x i| * D := by
  have ht := fun i => (hb i).sub (ha i)
  have hu := ((hB.sub hA).sub (coordinates ht v)).abs
  have hv := tendsto_finsetSum Finset.univ (fun i _ => (ht i).abs.mul_const D)
  exact le_of_tendsto_of_tendsto hu hv ((hn.and h).mono fun j hj => secant hj.1 hj.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk
