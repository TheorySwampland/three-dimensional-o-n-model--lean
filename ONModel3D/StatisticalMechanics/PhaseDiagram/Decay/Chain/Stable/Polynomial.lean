module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Stable.Graph
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Limit

/-! Nonvanishing for the words of a boundary state in closed form, item 8 of decay-vanish.md,
section four. For labels at any sites and coefficients in the closed right half plane, one more
label divided by the word lies in the closed right half plane. A fixed label is the factor with
`y = 0` and `a = 1`, a fixed double label is given by two equal factors. The inequality is
proved on the dyadic tori and passes to the state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open StatisticalMechanics.LeeYang (prior partition)
open LayerBridge.Capacity (exchange continuous_exchange exchange_eq_torus)
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {T : Type} [AddCommGroup T] [Fintype T] {K : List (ℝ × ℂ × Bool × Site)}
  {F : SpinConfiguration N → ℂ}

theorem continuous_signed_coord {X : Type*} (i j : Fin N) (s : Bool) (x : X) :
    Continuous fun σ : X → Spin N => signed s (coord i j (σ x)) := by
  have h : Continuous fun σ : X → Spin N => coord i j (σ x) :=
    (continuous_coord i j).comp (continuous_apply x)
  cases s
  · exact Complex.continuous_conj.comp h
  · exact h

theorem continuous_factors {X : Type*} (i j : Fin N) (K : List (ℝ × ℂ × Bool × X)) :
    Continuous (factors (X := X) i j K) :=
  continuous_list_prod _ fun _ _ =>
    continuous_const.add (continuous_const.mul (continuous_signed_coord i j _ _))

/-- The mean of a complex function in a periodic state. -/
theorem integral_torus (β : ℝ) (p : Site →+ T) (hF : Continuous F) :
    (∫ σ, F σ ∂(torusState N β p).toMeasure) =
      (∫ η, F (extendPeriod p η) * (Real.exp (exchange Prod.fst (torusTarget p) (fun _ => β) η) : ℂ)
        ∂prior T N) / (partition (exchange (N := N) Prod.fst (torusTarget p) fun _ => β) : ℂ) := by
  have h1 (G : SpinConfiguration N → ℝ) (hG : Continuous G) :
      (∫ σ, G σ ∂(torusState N β p).toMeasure) =
        (∫ η, G (extendPeriod p η) * Real.exp (exchange Prod.fst (torusTarget p) (fun _ => β) η)
          ∂prior T N) / partition (exchange (N := N) Prod.fst (torusTarget p) fun _ => β) := by
    rw [torusState,integral_periodLaw p _ hG,integral_torusLaw]
    simp only [LeeYang.partition,exchange_eq_torus]
    rfl
  have h2 := Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_exchange (u := Prod.fst) (v := torusTarget p) (J := fun _ => β) N))
  have h3 : Continuous fun η : T → Spin N => F (extendPeriod p η) *
      (Real.exp (exchange Prod.fst (torusTarget p) (fun _ => β) η) : ℂ) :=
    (hF.comp (continuous_extendPeriod N p)).mul h2
  rw [← integral_re_add_im (hF.integrable_of_hasCompactSupport (.of_compactSpace _)),
    ← integral_re_add_im (μ := prior T N)
      (h3.integrable_of_hasCompactSupport (.of_compactSpace _))]
  have h4 := h1 (fun σ => (F σ).re) (Complex.continuous_re.comp hF)
  have h5 := h1 (fun σ => (F σ).im) (Complex.continuous_im.comp hF)
  simp only [RCLike.re_to_complex,RCLike.im_to_complex,Complex.re_mul_ofReal,
    Complex.im_mul_ofReal] at h4 h5 ⊢
  rw [h4,h5]
  have h6 (a b z : ℝ) : ((a / z : ℝ) : ℂ) + ((b / z : ℝ) : ℂ) * Complex.I =
      ((a : ℂ) + (b : ℂ) * Complex.I) / (z : ℂ) := by
    push_cast
    ring
  exact h6 _ _ _

/-- Complex means converge along the dyadic tori. -/
theorem integral_limit (h : Threshold.BoundaryState β ν) (hF : Continuous F) :
    Tendsto (fun k => ∫ σ, F σ ∂(torusState N β (dyadicProjection k)).toMeasure) atTop
      (𝓝 (∫ σ, F σ ∂ν.toMeasure)) := by
  have h1 (ρ : ProbabilityMeasure (SpinConfiguration N)) := integral_re_add_im (𝕜 := ℂ)
    (hF.integrable_of_hasCompactSupport (μ := ρ.toMeasure) (.of_compactSpace _))
  simp only [← h1]
  exact ((Complex.continuous_ofReal.tendsto _).comp (Duration.tendsto_observe h
    (Complex.continuous_re.comp hF))).add (((Complex.continuous_ofReal.tendsto _).comp
      (Duration.tendsto_observe h (Complex.continuous_im.comp hF))).mul_const _)

/-- One more label against the product of the factors in a boundary state. -/
theorem factors_state (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hK : ∀ p ∈ K, 0 ≤ p.1 ∧ 0 ≤ p.2.1.re) (s : Bool) (x : Site) :
    0 ≤ ((∫ σ, factors i j K σ * signed s (coord i j (σ x)) ∂ν.toMeasure) *
      conj (∫ σ, factors i j K σ ∂ν.toMeasure)).re := by
  classical
  have c1 := continuous_factors (X := Site) i j K
  have c2 := c1.mul (continuous_signed_coord i j s x)
  refine ge_of_tendsto (((Complex.continuous_re.tendsto _).comp ((integral_limit h c2).mul
    ((Complex.continuous_conj.tendsto _).comp (integral_limit h c1))))) (.of_forall fun k => ?_)
  let p := dyadicProjection k
  have h1 := factors_graph (Product.admits_exchange i Prod.fst (torusTarget p)
    fun _ => h.pos.le) hij (K := K.map fun q => (q.1,q.2.1,q.2.2.1,p q.2.2.2)) (fun q hq => by
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
      exact hK r hr) s (p x)
  have h2 (η : DyadicTorus k → Spin N) : factors i j (K.map fun q =>
      (q.1,q.2.1,q.2.2.1,p q.2.2.2)) η = factors i j K (extendPeriod p η) := by
    simp only [factors,List.map_map,Function.comp_def]
    rfl
  have hZ : 0 < partition (exchange (N := N) Prod.fst (torusTarget p) fun _ => β) :=
    StatisticalMechanics.LeeYang.partition_pos (continuous_exchange (u := Prod.fst) (v := torusTarget p) (J := fun _ => β) N)
  simp only [Function.comp_apply]
  rw [integral_torus β p c2,integral_torus β p c1,map_div₀,Complex.conj_ofReal,div_mul_div_comm,
    ← Complex.ofReal_mul,Complex.div_ofReal_re]
  refine div_nonneg ?_ (mul_pos hZ hZ).le
  simp only [h2] at h1
  simp only [Pi.mul_apply,mul_assoc]
  exact h1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
