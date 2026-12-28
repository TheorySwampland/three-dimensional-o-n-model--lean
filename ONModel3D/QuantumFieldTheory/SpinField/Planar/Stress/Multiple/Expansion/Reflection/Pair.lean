module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Reflection.Site
import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Reflection

/-! The reflection form at positive physical width is eventually
nonnegative. Both limits will be taken after the finite sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Reflection

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open ScalarStressKernel
open Fixed Fixed.Construction
open Fixed.Shell.Visitor (physical width ratio)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {Δ B r : ℝ} {m n : ℕ}

open StatisticalMechanics.Stiffness.Isotropy (reflected_form continuous_reindex)

def pairing (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ B r : ℝ) (j : ℕ) (u v : PositiveWord 2 (Fin 2)) : ℝ :=
  ∫ σ, word z Δ B r j u (σ ∘ axisReflection 0 0) * word z Δ B r j v σ ∂ν.toMeasure

theorem pairing_nonneg (hν : IsFreeBoundaryState betaChi ν) (z : Spacing → Spacing)
    (Δ B : ℝ) (u : Fin n → PositiveWord 2 (Fin 2)) (c : Fin n → ℝ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ k in atTop,
      0 ≤ ∑ i, ∑ j, c i * c j * pairing ν z Δ B r k (u i) (u j) := by
  filter_upwards [eventually_all.mpr fun i => sites_positive (u i)] with r hr
  filter_upwards [eventually_all.mpr hr] with k hk
  have h := reflected_form ((Threshold.reflected hν).1.axis 0 0) (continuous_reindex _)
    Finset.univ (fun i σ => c i * word z Δ B r k (u i) σ)
    (fun i => continuous_const.mul (word_continuous z Δ B r k (u i)))
    (fun i => sites r k (u i))
    (fun i σ τ he => congrArg (c i * ·) (word_local z Δ B r k (u i) he))
    (fun i _ y hy => by
      change 0 ≤ 2 * y 0
      exact mul_nonneg (by decide) (hk i y hy).le)
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [pairing, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun σ => by ring)

theorem pairing_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ B r : ℝ) (k : ℕ) (u v : PositiveWord 2 (Fin 2)) :
    pairing ν z Δ B r k u v = product ν z Δ B r k
      (Fin.append (transform Mirror.frame ∘ u.label) v.label) (Mirror.centers k u v) := by
  apply integral_congr_ae
  refine Eventually.of_forall fun σ => ?_
  simp only [word, Mirror.centers, Fin.prod_univ_add, Function.comp_apply, Fin.append_left,
    Fin.append_right, factor_reflect]

theorem pairing_limit (hL : ∀ n (l : Fin n → Fin 2 ⊕ Tensor) (v : Config 2 n),
    Function.Injective v → LatticeLimit ν z Δ B l v) (u v : PositiveWord 2 (Fin 2)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Tendsto (fun k => pairing ν z Δ B r k u v)
      atTop (𝓝 (reflectedPairing (read ν z Δ B r) u v)) := by
  filter_upwards [hL _ (Fin.append (transform Mirror.frame ∘ u.label) v.label) _
    (Mirror.reflected_distinct u v)] with r hr
  simp only [pairing_eq]
  exact hr _ (Mirror.tendsto_centers u v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Reflection
end
