module

public import ONModel3D.StatisticalMechanics.CenterPlane.Flip
public import ONModel3D.StatisticalMechanics.CenterPlane.ConditionalSign
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic.Ring

/-! Conditional reflection positivity on the central plane,
center-plane/short.md, lines 56–61. A countable intersection followed
by continuity gives one full-measure set for all real coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open MeasureTheory

variable {N : ℕ+} {μ : ProbabilityMeasure (SpinConfiguration N)} {k : Fin 3}
    {F G : C(SpinConfiguration N, ℝ)}

def gram (μ : ProbabilityMeasure (SpinConfiguration N)) (k : Fin 3)
    (F G : C(SpinConfiguration N, ℝ)) : SpinConfiguration N → ℝ :=
  μ.toMeasure[⇑(F * reflected k G) | observed N (plane k)]

theorem conditional_square (hp : Positive k μ)
    (hF : DependsOn (⇑F) {x : Site | 0 ≤ x k}) :
    ∀ᵐ σ ∂μ.toMeasure, 0 ≤ gram μ k F F σ := by
  refine condExp_nonneg_of_squares (F * reflected k F) fun H hH => ?_
  have hd : DependsOn (⇑(H * F)) {x : Site | 0 ≤ x k} := by
    intro σ τ he
    have he' : ∀ x ∈ plane k, σ x = τ x := fun x hx => he x (show x k = 0 from hx).ge
    rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, hH he', hF he]
  refine (hp _ (H * F).continuous hd).trans_eq (integral_congr_ae ?_)
  filter_upwards with σ
  change H σ * F σ * (H (flip k σ) * F (flip k σ)) = H σ ^ 2 * (F σ * F (flip k σ))
  rw [hH (x := flip k σ) (y := σ) (fun _ hx => flip_plane k σ hx)]
  ring

private theorem gram_add_smul (μ : ProbabilityMeasure (SpinConfiguration N)) (k : Fin 3)
    (F G H : C(SpinConfiguration N, ℝ)) (t : ℝ) :
    gram μ k (F + t • G) H =ᵐ[μ.toMeasure] gram μ k F H + t • gram μ k G H := by
  have he : ⇑((F + t • G) * reflected k H) =
      ⇑(F * reflected k H) + t • ⇑(G * reflected k H) := by
    funext σ
    simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc]
  have hi (A : C(SpinConfiguration N, ℝ)) : Integrable (⇑A) μ.toMeasure :=
    A.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold gram
  rw [he]
  exact (condExp_add (hi _) ((hi _).smul t) _).trans
    (Filter.EventuallyEq.rfl.add (condExp_smul t _ _))

theorem conditional_gram (hr : Reflects k μ) (hp : Positive k μ)
    (hF : DependsOn (⇑F) {x : Site | 0 ≤ x k})
    (hG : DependsOn (⇑G) {x : Site | 0 ≤ x k}) :
    ∀ᵐ σ ∂μ.toMeasure, ∀ t : ℝ,
      0 ≤ gram μ k F F σ + 2*t * gram μ k F G σ + t^2 * gram μ k G G σ := by
  have swap (A B : C(SpinConfiguration N, ℝ)) :
      gram μ k A B =ᵐ[μ.toMeasure] gram μ k B A := hr.condExp_swap A B
  have bound (t : ℝ) : ∀ᵐ σ ∂μ.toMeasure,
      0 ≤ gram μ k F F σ + 2*t * gram μ k F G σ + t^2 * gram μ k G G σ := by
    let H := F + t • G
    have hd : DependsOn (⇑H) {x : Site | 0 ≤ x k} := by
      intro σ τ he
      simp only [H, ContinuousMap.add_apply, ContinuousMap.smul_apply, hF he, hG he]
    filter_upwards [conditional_square hp hd, gram_add_smul μ k F G H t,
      swap F H, swap G H, gram_add_smul μ k F G F t, gram_add_smul μ k F G G t,
      swap G F] with σ hσ h₁ h₂ h₃ h₄ h₅ h₆
    refine hσ.trans_eq ?_
    change gram μ k (F + t • G) H σ = _
    rw [h₁, Pi.add_apply, Pi.smul_apply, h₂, h₃]
    unfold H
    rw [h₄, h₅, Pi.add_apply, Pi.smul_apply, Pi.add_apply, Pi.smul_apply, h₆]
    simp only [smul_eq_mul]
    ring
  filter_upwards [ae_all_iff.mpr fun t : ℚ => bound t] with σ hσ
  exact isClosed_property Rat.denseRange_cast (isClosed_le continuous_const (by fun_prop)) hσ

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
