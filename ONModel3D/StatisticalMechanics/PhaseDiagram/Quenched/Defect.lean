module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Cost
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.State
public import ONModel3D.StatisticalMechanics.PhaseDiagram.TorusDLR

/-! Delete all perturbations in a fixed local window, as in
continuity/quenched.md, line 80. The resulting density is constant in
the overwrite integral of TorusDLR. If the window misses all marks,
only the weak linear field contributes to the change in score. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation

open MeasureTheory
open scoped Classical

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] (P : Perturbation N)
  {s x B : ℝ} {S : Finset Site}

def eraseScore (π : Site →+ T) (Λ : Finset Site) (s x : ℝ) (ω : T → Option (Fin 3))
    (η : PeriodicConfig N T) : ℝ :=
  ∑ a ∈ Finset.univ \ Λ.image π, (s * P.linear x (η a) + P.mark (ω a) (η a))

theorem continuous_eraseScore (π : Site →+ T) (Λ : Finset Site) (s x : ℝ)
    (ω : T → Option (Fin 3)) : Continuous (P.eraseScore π Λ s x ω) :=
  continuous_finsetSum _ fun a _ =>
    (((P.continuous_linear x).comp (continuous_apply a)).const_mul s).add
      ((P.continuous_mark (ω a)).comp (continuous_apply a))

def erasedLaw (β : ℝ) (π : Site →+ T) (Λ : Finset Site) (s x : ℝ) (ω : T → Option (Fin 3)) :
    ProbabilityMeasure (PeriodicConfig N T) :=
  ⟨(torusLaw N β π).toMeasure.tilted (P.eraseScore π Λ s x ω), isProbabilityMeasure_tilted
    ((P.continuous_eraseScore π Λ s x ω).rexp.integrable_of_hasCompactSupport (.of_compactSpace _))⟩

theorem eraseScore_overwrite (π : Site →+ T) (Λ : Finset Site) (s x : ℝ)
    (ω : T → Option (Fin 3)) (hi : Set.InjOn π (Λ : Set Site)) (σ : PeriodicConfig N T)
    (η : Pattern N Λ) :
    P.eraseScore π Λ s x ω (overwrite (patchEmbedding π Λ hi) σ η) = P.eraseScore π Λ s x ω σ := by
  unfold eraseScore
  refine Finset.sum_congr rfl fun t ht => ?_
  have hm : t ∉ Set.range (patchEmbedding π Λ hi) := by
    rintro ⟨y,hy⟩
    exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_image.mpr ⟨y.val,y.property,hy⟩)
  rw [overwrite_outside _ _ _ hm]

theorem abs_score_sub_eraseScore_le (π : Site →+ T) (Λ : Finset Site) (hs : 0 ≤ s)
    (hlin : ∀ v, |P.linear x v| ≤ B) (ω : T → Option (Fin 3))
    (hω : ∀ a ∈ Λ, ω (π a) = none) (η : PeriodicConfig N T) :
    |P.score s x ω η - P.eraseScore π Λ s x ω η| ≤ s * Λ.card * B := by
  have hB := (abs_nonneg _).trans (hlin (η 0))
  rw [P.score_apply, ← Finset.sum_sdiff (Finset.subset_univ (Λ.image π)), eraseScore,
    add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _a ∈ Λ.image π, s * B := by
      refine Finset.sum_le_sum fun t ht => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
      rw [hω a ha, P.mark_none, add_zero, abs_mul, abs_of_nonneg hs]
      exact mul_le_mul_of_nonneg_left (hlin _) hs
    _ = ((Λ.image π).card : ℝ) * (s * B) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Λ.card : ℝ) * (s * B) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) (mul_nonneg hs hB)
    _ = _ := by ring

theorem sum_mass_window_mark_le (π : Site →+ T) (Λ : Finset Site) (hs : Valid s P.c) :
    (∑ ω, mass s P.c ω * (if ∀ a ∈ Λ, ω (π a) = none then 0 else 1)) ≤
      s * Λ.card * ∑ i, P.c i := by
  have h (ω : T → Option (Fin 3)) :
      (if ∀ a ∈ Λ, ω (π a) = none then (0 : ℝ) else 1) ≤
        ∑ a ∈ Λ, nonemptyMark (ω (π a)) := by
    have hn (a : Site) (_ : a ∈ Λ) := nonemptyMark_nonneg (ω (π a))
    split
    · exact Finset.sum_nonneg hn
    · rename_i he
      push Not at he
      obtain ⟨a, ha, hω⟩ := he
      simpa only [nonemptyMark, ite_eq_right hω] using Finset.single_le_sum hn ha
  refine (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω)
    (mass_nonneg hs.nonneg hs.coeff hs.total ω)).trans_eq ?_
  conv_lhs => simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [sum_mass_nonemptyMark, Finset.sum_const, nsmul_eq_mul]
  ring

theorem integral_resample_erased (β : ℝ) (π : Site →+ T) (Λ : Finset Site) (s x : ℝ)
    (ω : T → Option (Fin 3)) (hp : Set.InjOn π (↑(neighborhood Λ ∪ S) : Set Site))
    (F : C(Pattern N S,ℝ)) :
    (∫ σ, observe F σ ∂(periodLaw π (P.erasedLaw β π Λ s x ω)).toMeasure) =
      ∫ σ, resample β Λ (observe F) σ ∂(periodLaw π (P.erasedLaw β π Λ s x ω)).toMeasure := by
  let G := fun σ => observe F σ - resample β Λ (observe F) σ
  have hg : Continuous G := (observe F).continuous.sub (continuous_resample _ _ _)
  apply sub_eq_zero.mp
  rw [← integral_sub ((observe F).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_resample β Λ (observe F)).integrable_of_hasCompactSupport (.of_compactSpace _))]
  change (∫ σ, G σ ∂(periodLaw π (P.erasedLaw β π Λ s x ω)).toMeasure) = 0
  rw [integral_periodLaw π _ hg, erasedLaw, ProbabilityMeasure.coe_mk, integral_tilted,
    integral_torusLaw]
  simp only [smul_eq_mul]
  refine div_eq_zero_iff.mpr (.inl ?_)
  have hn : Set.InjOn π (neighborhood Λ : Set Site) := hp.mono Finset.subset_union_left
  have hi := hn.mono (subset_neighborhood Λ)
  let j := patchEmbedding π Λ hi
  let Z := ∫ σ, Real.exp (P.eraseScore π Λ s x ω σ) ∂(torusLaw N β π).toMeasure
  apply integral_spinProduct_zero_of_overwrite j
  · exact ((((P.continuous_eraseScore π Λ s x ω).rexp.div_const Z).mul
      (hg.comp (continuous_extendPeriod N π))).mul
      (continuous_torusWeight N β π)).integrable_of_hasCompactSupport (.of_compactSpace _)
  intro σ
  obtain ⟨c, hc⟩ := factor_torusWeight β hn σ
  have he (η : Pattern N Λ) : G (extendPeriod π (overwrite j σ η)) =
      G (fillRegion Λ (extendPeriod π σ) η) := overwrite_local_identity β hp F σ η
  have hw (η : Pattern N Λ) : torusWeight β π (overwrite j σ η) =
      weight β Λ (fun x => (extendPeriod π σ x).val) η * c := hc η
  have hz := congrArg (fun r : ℝ => Real.exp (P.eraseScore π Λ s x ω σ) / Z * (r * c))
    (integral_centered β Λ (observe F) (extendPeriod π σ))
  rw [zero_mul, mul_zero, ← integral_mul_const, ← integral_const_mul] at hz
  refine Eq.trans ?_ hz
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  dsimp only
  rw [he, hw, P.eraseScore_overwrite π Λ s x ω hi, mul_assoc, ← mul_assoc (G _)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation
end
