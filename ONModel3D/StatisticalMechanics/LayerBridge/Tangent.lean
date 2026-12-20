module

public import ONModel3D.StatisticalMechanics.Lateral.Stationary
import Mathlib.Algebra.Ring.Periodic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases

/-! In-plane translation invariance and detection by the normal probes,
ising-ii/lateral.md, lines 14–30 and 75–79. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open Filter MeasureTheory Lateral
open scoped Topology

variable {N : ℕ+} {β : ℝ} {k : Fin 3} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

def Tangent (k : Fin 3) (μ : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ x : Site, x k = 0 → translate x μ = μ

theorem Tangent.of_axes (h : ∀ j : Fin 3, j ≠ k → translate (Pi.single j 1) μ = μ) :
    Tangent k μ := by
  intro x hx
  have ht (j : Fin 3) : translate (Pi.single j (x j)) μ = μ := by
    by_cases hj : j = k
    · rw [hj, hx, Pi.single_zero, translate_zero]
    have hp : Function.Periodic (fun y => translate y μ) (Pi.single j 1) := by
      intro y
      dsimp only
      rw [add_comm, ← translate_add, h j hj]
    simpa only [← Pi.single_smul, zsmul_eq_mul, mul_one, Int.cast_id, translate_zero] using
      hp.zsmul_eq (x j)
  rw [← Finset.univ_sum_single x, Fin.sum_univ_three]
  simp only [← translate_add, ht]

theorem Tangent.normal (h : Tangent k μ) (hβ : 0 < β) (hm : IsGibbsState β μ)
    (hu : ∀ ρ, IsTranslationInvariant ρ → IsGibbsState β ρ → ρ = ν)
    (hg : IsGibbsState β ν) (hp : IsPureGibbsState β ν) :
    Tendsto (fun z : ℤ => translate (Pi.single k z) μ) cofinite (𝓝 ν) := by
  let e (i : Fin 2) : Site := Pi.single (k.succAbove i) 1
  have he (i : Fin 2) : e i k = 0 := Pi.single_eq_of_ne (k.ne_succAbove i) _
  have hi : LinearIndependent ℤ ![e 0, e 1] := by
    rw [show ![e 0, e 1] = e by funext i; fin_cases i <;> rfl]
    exact (Pi.linearIndependent_single_one (Fin 3) ℤ).comp k.succAbove
      (Fin.succAbove_right_injective (p := k))
  exact normal_limit hβ hm hu hg hp hi (h _ (he 0)) (h _ (he 1)) (he 0) (he 1)

theorem Tangent.translate (h : Tangent k μ) (x : Site) : Tangent k (translate x μ) := by
  intro y hy
  rw [translate_add, add_comm x y, ← translate_add, h y hy]

theorem eq_of_tangent_probes (hβ : 0 < β) (hm : IsGibbsState β μ)
    (hu : ∀ ρ, IsTranslationInvariant ρ → IsGibbsState β ρ → ρ = ν)
    (hp : IsPureGibbsState β ν) (h : Tangent k μ)
    (hz : ∀ ξ, IsGibbsState β ξ → Tangent k ξ → ∀ S : Finset Site,
      (∀ x ∈ S, x k = 0) → ∀ a d : C(Pattern N S, ℝ), response ξ (probe β k a d) 0 = 0) :
    μ = ν := by
  apply eq_of_two_step hm hu hp
  intro j
  by_cases hj : j = k
  · subst j
    have hs := gibbs_translate hm (Pi.single k 1)
    exact two_step_of_reflected k (reflected_eq hβ hm k (hz _ hm h))
      (reflected_eq hβ hs k (hz _ hs (h.translate _)))
  · exact h _ (Pi.single_eq_of_ne (Ne.symm hj) _)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
