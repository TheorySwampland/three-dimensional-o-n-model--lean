module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.TorusRatio
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Exclusion

/-! Normalization of the product of isolated ratios in continuity/quenched.md,
lines 39–43. Isolation puts the remaining factors outside each resampled window. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open MeasureTheory

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
    {π : Site →+ T} {Λ : Finset Site} {W : T → Spin N → ℝ} {b B : ℝ}
    {I : Finset T} {ω : T → Option (Fin 3)}

theorem integral_ratio_product (β : ℝ) (hp : Set.InjOn π (neighborhood Λ : Set Site))
    (hW : ∀ a, Continuous (W a)) (hWB : ∀ a v, W a v ∈ Set.Icc b B) (hb : 0 < b)
    (hI : ∀ a ∈ I, Isolated (exclusion ((neighborhood Λ).image π)) ω a) :
    (∫ η, ∏ a ∈ I, conditionalRatio β Λ (hW a) (hWB a) hb
      (extendPeriod π (torusShift a η)) ∂(torusLaw N β π).toMeasure) = 1 := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have hi (u : T) (hu : u ∈ I) := hI u (Finset.mem_insert_of_mem hu)
    have hia := hI a (Finset.mem_insert_self a I)
    let F := fun η => ∏ u ∈ I, conditionalRatio β Λ (hW u) (hWB u) hb
      (extendPeriod π (torusShift u η))
    have hf : Continuous F := continuous_finsetProd I fun u _ =>
      (conditionalRatio β Λ (hW u) (hWB u) hb).continuous.comp
        ((continuous_extendPeriod N π).comp (continuous_torusShift N u))
    have hd : DependsOn F ((fun x : Site => a + π x) '' (Λ : Set Site))ᶜ := by
      intro η ξ he
      refine Finset.prod_congr rfl fun u hu => ?_
      apply dependsOn_conditionalRatio
      intro y hy
      apply he (u + π y)
      rintro ⟨x, hx, hxy⟩
      exact hia.neighborhood_add_ne (hi u hu) (fun h => ha (h.symm ▸ hu))
        x (subset_neighborhood Λ hx) y hy hxy
    simp only [Finset.prod_insert ha]
    exact (integral_torus_ratio β hp (hW a) (hWB a) hb a hf hd).trans (ih hi)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
