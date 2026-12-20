module

public import ONModel3D.StatisticalMechanics.Layer
public import ONModel3D.StatisticalMechanics.LayerChain.Pair
import ONModel3D.StatisticalMechanics.LayerChain.Union

/-! Adjacent layers determine invariance in the direction of the prism.
See ising-ii/center.md, lines 101–124, and prism/layer.md, lines 66–78. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism

open MeasureTheory LayerChain

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

private theorem factor_shiftRead (S : Finset Site) (a : Site) (F : C(SpinConfiguration N, ℝ))
    (hd : DependsOn (⇑F) ((fun x => x + a) '' (S : Set Site))) :
    ∃ T : C(Pattern N S, ℝ), ∀ σ, F σ = T (shiftRead S a σ) := by
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  let τ : SpinConfiguration N := fun _ => s
  let T : C(Pattern N S, ℝ) := ⟨fun η => F (shift (-a) (fillRegion S τ η)),
    F.continuous.comp ((continuous_shift _).comp (continuous_fill _ _))⟩
  refine ⟨T, fun σ => ?_⟩
  change F σ = F (shift (-a) (fillRegion S τ (shiftRead S a σ)))
  apply hd
  rintro _ ⟨x, hx, rfl⟩
  change σ (x + a) = fillRegion S τ (shiftRead S a σ) (-a + (x + a))
  rw [add_comm x a, neg_add_cancel_left, fillRegion, dite_eq_left (show x ∈ S from hx)]
  exact congrArg σ (add_comm _ _)

theorem translate_eq_of_adjacent (hβ : 0 < β) (hg : IsGibbsState β μ) (k : Fin 3)
    (h : ∀ S : Finset Site, (∀ x ∈ S, x k = 0) → ∀ F G : C(Pattern N S, ℝ),
      (∫ σ, F (shiftRead S 0 σ) * G (shiftRead S (Pi.single k 1) σ) ∂μ.toMeasure) =
        ∫ σ, F (shiftRead S (Pi.single k 1) σ) * G (shiftRead S (Pi.single k 2) σ)
          ∂μ.toMeasure) :
    translate (Pi.single k 1) μ = μ := by
  let a : Site := Pi.single k 1
  have ha : a + a = (Pi.single k 2 : Site) := by
    unfold a
    rw [← Pi.single_add]
    rfl
  symm
  apply eq_of_two_layers hβ hg (gibbs_translate hg a) k 0
  intro T ht H
  let p (x : Site) := x - Pi.single k (x k)
  let S := T.image p
  have hS : ∀ x ∈ S, x k = 0 := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    simp [p]
  let U (u : Site) := (fun x => x + u) '' (S : Set Site)
  have hsub : (T : Set Site) ⊆ U 0 ∪ U a := by
    intro x hx
    have hm : p x ∈ S := Finset.mem_image_of_mem p hx
    have hl : 0 ≤ x k ∧ x k ≤ 0 + 1 := ht hx
    by_cases h0 : x k = 0
    · exact .inl ⟨p x, hm, by simp [p, h0]⟩
    · exact .inr ⟨p x, hm, by simp [p, show x k = 1 by omega, a]⟩
  refine AgreesOn.observe_eq (agreesOn_union_of_products (U := U 0) (V := U a) ?_) T hsub H
  intro F hF G hG
  obtain ⟨f, hf⟩ := factor_shiftRead S 0 F hF
  obtain ⟨g, hgr⟩ := factor_shiftRead S a G hG
  have hc : Continuous (fun σ => F σ * G σ) := F.continuous.mul G.continuous
  rw [integral_translate a μ hc]
  simp_rw [hf, hgr, shiftRead_shift, zero_add, ha]
  exact h S hS f g

theorem translationInvariant_of_steps (h : ∀ k : Fin 3, translate (Pi.single k 1) μ = μ) :
    IsTranslationInvariant μ := by
  rw [translationInvariant_iff]
  let H : AddSubgroup Site :=
    { carrier := {a | translate a μ = μ}
      zero_mem' := translate_zero μ
      add_mem' := fun {a b} ha hb => by
        change translate (a + b) μ = μ
        rw [← translate_add, show translate a μ = μ from ha]
        exact hb
      neg_mem' := fun {a} ha => by
        have he := translate_add (-a) a μ
        rw [add_neg_cancel, translate_zero, show translate a μ = μ from ha] at he
        exact he }
  intro x
  change x ∈ H
  rw [← Finset.univ_sum_single x]
  apply H.sum_mem
  intro k _
  have hs := H.zsmul_mem (show (Pi.single k 1 : Site) ∈ H from h k) (x k)
  simpa only [← Pi.single_smul, zsmul_eq_mul, mul_one, Int.cast_id] using hs

end QFTModel.ONModel3D.StatisticalMechanics.Prism
end
