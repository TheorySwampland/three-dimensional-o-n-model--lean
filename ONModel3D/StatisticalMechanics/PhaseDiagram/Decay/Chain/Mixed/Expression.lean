module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Bound

/-! Finite real linear combinations of mixed words. The support of every summand and
the sum of the absolute coefficients are controlled separately, so the number of lattice
sites sampled by a window does not enter the slab estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- A combination of words satisfying `P`, with sum of absolute coefficients at most `C`. -/
def Expression (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (P : List (Label N) → Prop) (C : ℝ) (F : SpinConfiguration N → ℂ) : Prop :=
  ∃ (α : Type) (s : Finset α) (c : α → ℝ) (W : α → List (Label N)), (∑ k ∈ s, |c k|) ≤ C ∧
    (∀ k ∈ s, P (W k)) ∧ ∀ σ, F σ = ∑ k ∈ s, (c k : ℂ) * value i j ν R (W k) σ

variable {R : ℕ} {P Q : List (Label N) → Prop} {C D : ℝ}
  {F G : SpinConfiguration N → ℂ} {V : List (Label N)}

theorem Expression.single (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (c : ℝ) (hV : P V) (hc : |c| ≤ C) :
    Expression i j ν R P C (fun σ => (c : ℂ) * value i j ν R V σ) := by
  exact ⟨Unit,{()},fun _ => c,fun _ => V,by simpa using hc,fun _ _ => hV,fun _ => by simp⟩

theorem Expression.mono (h : Expression i j ν R P C F) (hp : ∀ W, P W → Q W) (hc : C ≤ D) :
    Expression i j ν R Q D F := by
  obtain ⟨α,s,c,W,h1,h2,h3⟩ := h
  exact ⟨α,s,c,W,h1.trans hc,fun k hk => hp _ (h2 k hk),h3⟩

theorem Expression.add (h : Expression i j ν R P C F) (h' : Expression i j ν R P D G) :
    Expression i j ν R P (C + D) (fun σ => F σ + G σ) := by
  obtain ⟨α,s,c,W,h1,h2,h3⟩ := h
  obtain ⟨γ,t,d,U,g1,g2,g3⟩ := h'
  refine ⟨α ⊕ γ,s.disjSum t,Sum.elim c d,Sum.elim W U,?_,?_,?_⟩
  · rw [Finset.sum_disjSum]
    exact add_le_add h1 g1
  · rintro (k | k) hk
    · exact h2 _ (Finset.inl_mem_disjSum.mp hk)
    · exact g2 _ (Finset.inr_mem_disjSum.mp hk)
  · intro σ
    beta_reduce
    rw [h3,g3,Finset.sum_disjSum]
    rfl

theorem Expression.append (h : Expression i j ν R P C F)
    (hp : ∀ W, P W → Q (W ++ V)) :
    Expression i j ν R Q C (fun σ => F σ * value i j ν R V σ) := by
  obtain ⟨α,s,c,W,h1,h2,h3⟩ := h
  refine ⟨α,s,c,fun k => W k ++ V,h1,fun k hk => hp _ (h2 k hk),fun σ => ?_⟩
  beta_reduce
  rw [h3,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [value_append,mul_assoc]

theorem Expression.continuous (h : Expression i j ν R P C F) : Continuous F := by
  obtain ⟨α,s,c,W,_,_,h1⟩ := h
  rw [funext h1]
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_value _)

theorem Expression.local_ (h : Expression i j ν R P C F) {A : Finset Site}
    (hs : ∀ W, P W → ∀ d ∈ W, d.site ∈ A) (σ τ : SpinConfiguration N) (he : Set.EqOn σ τ A) :
    F σ = F τ := by
  obtain ⟨α,s,c,W,_,h1,h2⟩ := h
  rw [h2,h2]
  exact Finset.sum_congr rfl fun k hk => congrArg _ (value_congr fun d hd => he (hs _ (h1 k hk) d hd))

theorem Expression.mirror (h : Expression i j ν R P C F) (m : Normal) (k : ℤ)
    (hq : ∀ W, P W → Q ((W.map (Label.push (m.mirror k))).map Label.flip)) :
    Expression i j ν R Q C (fun σ => conj (F (σ ∘ m.mirror k))) := by
  obtain ⟨α,s,c,W,h1,h2,h3⟩ := h
  refine ⟨α,s,c,fun l => ((W l).map (Label.push (m.mirror k))).map Label.flip,
    h1,fun l hl => hq _ (h2 l hl),fun σ => ?_⟩
  simp only [h3,map_sum,map_mul,Complex.conj_ofReal,value_flip,value_push]

/-- Test a linear combination against one observable. -/
theorem Expression.against (h : Expression i j ν R P C F) (hG : Continuous G)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ W, P W →
      |(∫ σ, value i j ν R W σ * G σ ∂ν.toMeasure).re| ≤ M) :
    |(∫ σ, F σ * G σ ∂ν.toMeasure).re| ≤ C * M := by
  obtain ⟨α,s,c,W,h1,h2,h3⟩ := h
  have hi (k : α) : Integrable
      (fun σ => (c k : ℂ) * (value i j ν R (W k) σ * G σ)) ν.toMeasure :=
    (continuous_const.mul ((continuous_value _).mul hG)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [h3,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ fun k _ => hi k,Complex.re_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h1 hM))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [integral_const_mul,Complex.re_ofReal_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hb _ (h2 k hk)) (abs_nonneg _)

theorem Expression.pair (h : Expression i j ν R P C F) (h' : Expression i j ν R Q D G)
    {M : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hb : ∀ V, P V → ∀ W, Q W → |mean i j ν R (V ++ W)| ≤ M) :
    |(∫ σ, F σ * G σ ∂ν.toMeasure).re| ≤ C * (D * M) := by
  refine h.against h'.continuous (mul_nonneg hD hM) fun V hV => ?_
  simp only [mul_comm _ (G _)]
  refine h'.against (continuous_value V) hM fun W hW => ?_
  simpa only [mean,value_append,mul_comm _ (value i j ν R W _)] using hb V hV W hW

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
