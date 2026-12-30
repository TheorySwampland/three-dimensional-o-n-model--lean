module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Approach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Test.Limit
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! At the central layer, estimates on bounded cube tests suffice to
bound the coefficients and pass to their limits in detector coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Row

open Filter Asymptotics Finset Reference Meet Meet.Posterior Module
open scoped Topology

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {F : ℕ → Row (Test.tests A) X} {r : Row (Test.tests A) X}

structure Returns (l : Filter ℕ) (F : ℕ → Row (Test.tests A) X)
    (r : Row (Test.tests A) X) : Prop where
  bound : ∀ k, ∃ a : ℕ, ∃ C ≥ (0 : ℝ), ∀ᶠ s in l, ∀ v,
    Test.Spatial ((F s).terms (k+1) v) a (C * ∏ i, ‖v i‖)
  words : ∀ k v S x, Tendsto (fun s => (F s).terms (k+1) v ((Test.tests A).word S x))
    l (𝓝 (r.terms (k+1) v ((Test.tests A).word S x)))

namespace Returns

variable (h : Returns l F r)

include h

theorem bounded : BoundedCoeff l (fun s => (F s).terms) := by
  intro k
  cases k with
  | zero =>
    simp only [Row.zero]
    exact isBigO_zero _ _
  | succ k =>
    obtain ⟨a,C,hC,hb⟩ := h.bound k
    apply IsBigO.of_bound (Test.factor a * C)
    filter_upwards [hb] with s hs
    rw [norm_one,mul_one]
    apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (Test.factor_nonneg _) hC)
    intro v
    rw [mul_assoc]
    exact (hs v).norm

theorem limit (k : ℕ) (v : Fin (k+1) → X) :
    Tendsto (fun s => (F s).terms (k+1) v) l (𝓝 (r.terms (k+1) v)) := by
  obtain ⟨a,C,_,hb⟩ := h.bound k
  exact Test.limit (hb.mono fun _ hs => hs v) (h.words k v)

theorem linear [FiniteDimensional ℝ X] :
    Tendsto (fun s => first (F s).terms) l (𝓝 (first r.terms)) := by
  let b := Module.finBasis ℝ X
  let M := Fintype.card (Fin (finrank ℝ X)) • ‖b.equivFunL.toContinuousLinearMap‖
  let D (s : ℕ) := first (F s).terms - first r.terms
  have ht (j : Fin (finrank ℝ X)) : Tendsto (fun s => ‖D s (b j)‖) l (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (h.limit 0 (fun _ => b j))
  have he := (tendsto_finsetSum univ fun j _ => ht j).const_mul M
  rw [sum_const_zero,mul_zero] at he
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun s => ?_) he)
  exact b.opNorm_le (sum_nonneg fun _ _ => norm_nonneg _) (fun j =>
    single_le_sum (f := fun i => ‖D s (b i)‖) (fun _ _ => norm_nonneg _) (mem_univ j))

end Returns

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Row
end
