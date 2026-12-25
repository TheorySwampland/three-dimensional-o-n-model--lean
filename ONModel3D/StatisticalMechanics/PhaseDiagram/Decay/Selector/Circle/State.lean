module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Remove
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Limit

/-! Words of labels at sites in a boundary state, as limits of the words on the dyadic tori:
the coefficient inequality of the optional labels, and the masses of the permutations against
the mean of double labels of null directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open Filter MeasureTheory Set Function
open scoped Topology
open Graph.Bridge

variable {ι : Type} [Fintype ι] {N : ℕ+} {i j : Fin N} {β : ℝ}
  {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The mean of one label at the sites `x k` for `k` in `s` and a second one for `k` in `D`. -/
def read (ν : ProbabilityMeasure (SpinConfiguration N)) (w : ι → Fin N → ℂ) (x : ι → Site)
    (s D : Finset ι) : ℂ :=
  ∫ σ, (∏ k ∈ s, look (w k) (x k) σ) * ∏ k ∈ D, look (w k) (x k) σ ∂ν.toMeasure

/-- The mean on a torus. -/
def turn (β : ℝ) (k : ℕ) (F : SpinConfiguration N → ℂ) : ℂ :=
  Graph.Source.average Prod.fst (torusTarget (dyadicProjection k)) (fun _ => β)
    fun η => F (extendPeriod (dyadicProjection k) η)

theorem turn_re (β : ℝ) (k : ℕ) {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
    turn β k (fun σ => (F σ : ℂ)) =
      ((∫ σ, F σ ∂(torusState N β (dyadicProjection k)).toMeasure : ℝ) : ℂ) := by
  rw [torusState, integral_periodLaw _ _ hF, integral_torusLaw, turn, Graph.Source.average, Complex.ofReal_div,
    ← integral_complex_ofReal]
  simp only [LayerBridge.Capacity.exchange_eq_torus, LeeYang.partition, Complex.ofReal_mul]
  rfl

/-- The means on the dyadic tori tend to the mean of the boundary state. -/
theorem tendsto_turn (h : Threshold.BoundaryState β ν) {F : SpinConfiguration N → ℂ}
    (hF : Continuous F) : Tendsto (fun k => turn β k F) atTop (𝓝 (∫ σ, F σ ∂ν.toMeasure)) := by
  have hi : Integrable F ν.toMeasure := hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1 (k : ℕ) : turn β k F = turn β k (fun σ => ((F σ).re : ℂ)) +
      Complex.I * turn β k fun σ => ((F σ).im : ℂ) := by
    have hc : Continuous (extendPeriod (N := N) (dyadicProjection k)) := continuous_extendPeriod N _
    simp only [turn]
    rw [← Graph.Source.average_const_mul]
    have h2 := Graph.Source.average_sum (u := Prod.fst) (v := torusTarget (dyadicProjection k))
      (J := fun _ => β) (Finset.univ : Finset Bool) (F := fun c η => if c then
        ((F (extendPeriod (dyadicProjection k) η)).re : ℂ) else
          Complex.I * ((F (extendPeriod (dyadicProjection k) η)).im : ℂ)) fun c _ => by
      cases c
      · simp only [Bool.false_eq_true, ite_false]
        exact continuous_const.mul (Complex.continuous_ofReal.comp
          (Complex.continuous_im.comp (hF.comp hc)))
      · simp only [ite_true]
        exact Complex.continuous_ofReal.comp (Complex.continuous_re.comp (hF.comp hc))
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] at h2
    rw [← h2]
    refine congrArg _ (funext fun η => ?_)
    rw [mul_comm Complex.I]
    exact (Complex.re_add_im _).symm
  have h3 : ∫ σ, F σ ∂ν.toMeasure = ((∫ σ, (F σ).re ∂ν.toMeasure : ℝ) : ℂ) +
      Complex.I * ((∫ σ, (F σ).im ∂ν.toMeasure : ℝ) : ℂ) := by
    have h4 := integral_re_add_im hi
    rw [← h4, mul_comm]
    rfl
  have hr : Continuous fun σ => (F σ).re := Complex.continuous_re.comp hF
  have hm : Continuous fun σ => (F σ).im := Complex.continuous_im.comp hF
  have h5 := (Complex.continuous_ofReal.tendsto _).comp (Duration.tendsto_observe h hr)
  have h6 := (Complex.continuous_ofReal.tendsto _).comp (Duration.tendsto_observe h hm)
  rw [h3]
  refine (h5.add (h6.const_mul Complex.I)).congr fun k => ?_
  rw [h1, turn_re β k hr, turn_re β k hm]
  rfl

omit [Fintype ι] in
theorem continuous_looks (w : ι → Fin N → ℂ) (x : ι → Site) (s D : Finset ι) :
    Continuous fun σ : SpinConfiguration N => (∏ k ∈ s, look (w k) (x k) σ) *
      ∏ k ∈ D, look (w k) (x k) σ :=
  (continuous_finsetProd _ fun _ _ => continuous_look _ _).mul
    (continuous_finsetProd _ fun _ _ => continuous_look _ _)

omit [Fintype ι] in
/-- The words on the tori. -/
theorem turn_word (β : ℝ) (k : ℕ) (w : ι → Fin N → ℂ) (x : ι → Site) (s D : Finset ι) :
    turn β k (fun σ => (∏ l ∈ s, look (w l) (x l) σ) * ∏ l ∈ D, look (w l) (x l) σ) =
      mom Prod.fst (torusTarget (dyadicProjection k)) (fun _ => β)
        (legs w (fun l => dyadicProjection k (x l)) s *
          legs w (fun l => dyadicProjection k (x l)) D) 1 := by
  rw [mom_one, turn]
  refine congrArg _ (funext fun η => ?_)
  simp only [legs, leg, look, map_mul, map_prod, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
