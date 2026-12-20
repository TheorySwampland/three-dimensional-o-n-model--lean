module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LimitMoment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Pure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Purity of the aligned state separates two translated Fourier readings.
The imaginary parts have zero mean, but their product must be retained
before taking the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY
namespace Current

variable {β : ℝ} {S T : Finset Site}

private def realPart (p : Charge ↥S) : C(Pattern 2 S,ℝ) :=
  ⟨fun η => re (p (points ↥S η)),
    continuous_re.comp ((map_continuous p).comp (points ↥S).continuous)⟩

private def imagPart (p : Charge ↥S) : C(Pattern 2 S,ℝ) :=
  ⟨fun η => im (p (points ↥S η)),
    continuous_im.comp ((map_continuous p).comp (points ↥S).continuous)⟩

private theorem mean_realPart (μ : ProbabilityMeasure (SpinConfiguration 2)) (p : Charge ↥S) :
    readings μ (observe (realPart p)) = (moment μ p).re :=
  integral_re ((continuous_character p).integrable_of_hasCompactSupport
    (μ := μ.toMeasure) (.of_compactSpace _))

private theorem mean_imagPart (μ : ProbabilityMeasure (SpinConfiguration 2)) (p : Charge ↥S) :
    readings μ (observe (imagPart p)) = (moment μ p).im :=
  integral_im ((continuous_character p).integrable_of_hasCompactSupport
    (μ := μ.toMeasure) (.of_compactSpace _))

private theorem tendsto_plus_product (hβ : 0 ≤ β)
    (F : C(Pattern 2 S,ℝ)) (G : C(Pattern 2 T,ℝ)) :
    Tendsto (fun a : Site => ∫ σ, observe F σ * observe G (shift a σ) ∂(plusState β).toMeasure)
      cofinite (𝓝 (readings (plusState β) (observe F) * readings (plusState β) (observe G))) := by
  have h := tendsto_lagCovariance_of_pure (plus_pure hβ) (plus_gibbs β) (observe F) G
  have ht := h.add_const (readings (plusState β) (observe F) * readings (plusState β) (observe G))
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards with a
  have he := integral_translate a (plusState β) (observe G).continuous
  rw [(translationInvariant_iff _).mp (plus_stationary hβ) a] at he
  rw [lagCovariance,← he,readings,readings,sub_add_cancel]

def jointMoment (β : ℝ) (p : Charge ↥S) (q : Charge ↥T) (a : Site) : ℝ :=
  ∫ σ, (character p σ * character q (shift a σ)).re ∂(plusState β).toMeasure

theorem abs_jointMoment_le (β : ℝ) (p : Charge ↥S) (q : Charge ↥T) (a : Site) :
    |jointMoment β p q a| ≤ 1 := by
  rw [jointMoment,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq (by simp)
  filter_upwards with σ
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [norm_mul,character,character,Circle.norm_coe,Circle.norm_coe,one_mul]

theorem abs_real_moment_le (μ : ProbabilityMeasure (SpinConfiguration 2)) (p : Charge ↥S) :
    |(moment μ p).re| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [moment]
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq (by simp)
  filter_upwards with σ
  exact (Circle.norm_coe _).le

theorem tendsto_jointMoment (hβ : 0 ≤ β) (p : Charge ↥S) (q : Charge ↥T) :
    Tendsto (jointMoment β p q) cofinite
      (𝓝 ((moment (plusState β) p).re * (moment (plusState β) q).re)) := by
  have h := (tendsto_plus_product hβ (realPart p) (realPart q)).sub
    (tendsto_plus_product hβ (imagPart p) (imagPart q))
  rw [mean_realPart,mean_realPart,mean_imagPart,
    (plus_dominates β).moment_real hβ (plus_gibbs β) p,zero_mul,sub_zero] at h
  apply h.congr'
  filter_upwards with a
  have hi (F : C(Pattern 2 S,ℝ)) (G : C(Pattern 2 T,ℝ)) :
      Integrable (fun σ => observe F σ * observe G (shift a σ)) (plusState β).toMeasure :=
    ((observe F).continuous.mul ((observe G).continuous.comp
      (continuous_shift a))).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_sub (hi (realPart p) (realPart q)) (hi (imagPart p) (imagPart q))]
  unfold jointMoment
  apply integral_congr_ae
  filter_upwards with σ
  rw [Complex.mul_re]
  rfl

variable {B D : Type} [Fintype B] [Fintype D]

/-- Away from a finite set of translations, the combined index is again
an embedding of distinct lattice arrows. -/
def joinArrow (j : B ↪ LatticeArrow) (k : D ↪ LatticeArrow) (a : Site)
    (ha : Disjoint (move a (sites k)) (sites j)) : B ⊕ D ↪ LatticeArrow where
  toFun := Sum.elim j (moveArrow a ∘ k)
  inj' := by
    have hn (i : B) (l : D) (he : j i = moveArrow a (k l)) : False := by
      have hi := source_mem j i
      rw [he] at hi
      exact Finset.disjoint_left.mp ha ((mem_move a _).mpr (source_mem k l)) hi
    rintro (i|l) (r|s) h
    · exact congrArg Sum.inl (j.injective h)
    · exact (hn i s h).elim
    · exact (hn r l h.symm).elim
    · exact congrArg Sum.inr (k.injective ((moveArrow a).injective h))

theorem character_joinArrow (j : B ↪ LatticeArrow) (k : D ↪ LatticeArrow) (a : Site)
    (ha : Disjoint (move a (sites k)) (sites j)) (r : B → ℕ) (s : D → ℕ)
    (σ : SpinConfiguration 2) :
    character (word (joinArrow j k a ha) (Sum.elim r s)) σ =
      character (word j r) σ * character (word k s) (shift a σ) := by
  rw [character_word,character_word,character_word,Fintype.prod_sum_type,Circle.coe_mul]
  simp only [joinArrow,Function.Embedding.coeFn_mk,Sum.elim_inl,Sum.elim_inr,
    Function.comp_apply,arrowValue_move]

theorem moment_joinArrow (β : ℝ) (j : B ↪ LatticeArrow) (k : D ↪ LatticeArrow) (a : Site)
    (ha : Disjoint (move a (sites k)) (sites j)) (r : B → ℕ) (s : D → ℕ) :
    (moment (plusState β) (word (joinArrow j k a ha) (Sum.elim r s))).re =
      jointMoment β (word j r) (word k s) a := by
  let p := word (joinArrow j k a ha) (Sum.elim r s)
  have hi := (continuous_character p).integrable_of_hasCompactSupport
    (μ := (plusState β).toMeasure) (.of_compactSpace _)
  refine (integral_re hi).symm.trans ?_
  unfold jointMoment
  apply integral_congr_ae
  filter_upwards with σ
  rw [show character p σ = _ from character_joinArrow j k a ha r s σ]
  rfl

end Current
end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
