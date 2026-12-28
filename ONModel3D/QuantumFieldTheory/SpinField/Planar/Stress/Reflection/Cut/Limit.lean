module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Cube

/-!
# Thermodynamic limit of the comparison

An observation may depend on infinitely many exterior sites. For free
finite volumes all unfilled spins are constant. Resetting such spins has
no effect on either integral in the estimate.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

variable {K : Type} [Fintype K] {β : ℝ}

theorem integral_reset {D Ω : Finset Site} (h : D ⊆ Ω)
    {F : Observable} (hf : Continuous F) :
    (∫ σ, F (reset (Ω : Set Site) σ) ∂(volumeLaw β D 0 (exterior 0)).toMeasure) =
    ∫ σ, F σ ∂(volumeLaw β D 0 (exterior 0)).toMeasure := by
  classical
  refine (integral_volumeLaw β D 0 (exterior 0) ⟨_, hf.comp (reset_continuous Ω)⟩).trans
    (Eq.trans ?_ (integral_volumeLaw β D 0 (exterior 0) ⟨_, hf⟩).symm)
  apply congrArg (finiteExpectation _ _ _)
  funext η
  change F (reset _ _) = F _
  apply congrArg F
  funext x
  by_cases hx : x ∈ Ω
  · simp [reset, hx]
  · have hx' : x ∉ D := fun hd => hx (h hd)
    simp [reset, hx, fillRegion, hx']

theorem Family.truncated_estimate {D S T : K → Finset Site} {Ω : Finset Site}
    (H : Family Ω D S T) {A : K → Set Site} (ha : ∀ k, A k ∩ ↑Ω ⊆ (S k : Set Site))
    (hβ : 0 ≤ β) (o : ↥Ω) {C : K → ℝ}
    (hC : ∀ k, 0 < C k) (hc : ∀ k, Cost β (D k) (S k) (T k) (C k))
    {F : K → Observable} (hf : ∀ k, Continuous (F k)) (hp : ∀ k σ, 0 ≤ F k σ)
    (hd : ∀ k, DependsOn (F k) (A k)) :
    (∫ σ, ∏ k, F k σ ∂(volumeLaw β Ω 0 (exterior 0)).toMeasure) ≤
      (∏ k, C k) * ∏ k, ∫ σ, F k σ ∂(volumeLaw β (D k) 0 (exterior 0)).toMeasure := by
  classical
  have hl (k : K) : DependsOn (fun σ => F k (reset Ω σ)) (S k : Set Site) := by
    intro σ τ hστ
    refine hd k fun x hx => ?_
    by_cases h : x ∈ Ω
    · simp [reset, h, hστ x (ha k ⟨hx, h⟩)]
    · simp [reset, h]
  rw [← integral_reset (Finset.Subset.refl Ω)
    (continuous_finsetProd Finset.univ fun k _ => hf k)]
  exact (H.estimate hβ o hC hc (fun k => (hf k).comp (reset_continuous Ω))
    (fun k _ => hp k _) hl).trans_eq
      (congrArg (_ * ·) (Finset.prod_congr rfl fun k _ => integral_reset (H.contains k) (hf k)))

theorem limit_estimate {Ω : ℕ → Finset Site} {D S T : ℕ → K → Finset Site}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : K → ProbabilityMeasure (SpinConfiguration 2)} {A : K → Set Site} {C : K → ℝ}
    (hβ : 0 ≤ β) (o : ∀ m, ↥(Ω m)) (hC : ∀ i, 0 < C i)
    (hν : Tendsto (fun m => volumeLaw β (Ω m) 0 (exterior 0)) atTop (𝓝 ν))
    (hμ : ∀ i, Tendsto (fun m => volumeLaw β (D m i) 0 (exterior 0)) atTop (𝓝 (μ i)))
    (hfam : ∀ᶠ m in atTop, Family (Ω m) (D m) (S m) (T m))
    (ha : ∀ᶠ m in atTop, ∀ i, A i ∩ ↑(Ω m) ⊆ (S m i : Set Site))
    (hc : ∀ᶠ m in atTop, ∀ i, Cost β (D m i) (S m i) (T m i) (C i))
    {F : K → Observable} (hf : ∀ i, IsBoundedObservable (F i)) (hd : ∀ i, DependsOn (F i) (A i)) :
    (∫ σ, ∏ i, |F i σ| ∂ν.toMeasure) ≤
      (∏ i, C i) * ∏ i, ∫ σ, |F i σ| ∂(μ i).toMeasure := by
  refine bounded_comparison ν μ A ?_ F hf hd
  intro X hX hp hl
  let f : C(SpinConfiguration 2, ℝ) :=
    ⟨fun σ => ∏ k, X k σ, continuous_finsetProd Finset.univ fun k _ => hX k⟩
  let g (k : K) : C(SpinConfiguration 2, ℝ) := ⟨_, hX k⟩
  have hlhs := ((ProbabilityMeasure.continuous_integral_continuousMap f).tendsto _).comp hν
  have hrhs := (tendsto_finsetProd Finset.univ fun k _ =>
    ((ProbabilityMeasure.continuous_integral_continuousMap (g k)).tendsto _).comp (hμ k)).const_mul
      (∏ k, C k)
  refine le_of_tendsto_of_tendsto hlhs hrhs ?_
  filter_upwards [hfam, ha, hc] with m H hm Hc
  exact H.truncated_estimate hm hβ (o m) hC Hc hX hp hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate
end
