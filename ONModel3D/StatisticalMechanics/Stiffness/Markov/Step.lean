module

public import ONModel3D.StatisticalMechanics.LayerChain.Limit

/-! One step of the finite chain of layers. The last factor is replaced by its
conditional mean on the preceding layer, while the other factor may read
all earlier layers. Every reading of one layer keeps its original law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov

open Filter MeasureTheory
open LayerChain CenterPlane

variable {N : ℕ+} {β : ℝ} {μ ρ : ProbabilityMeasure (SpinConfiguration N)}

theorem law_last (D : Stack N) {i n : ℕ} (hi : i + 1 ≤ n) (F : C(SpinConfiguration N,ℝ))
    (hF : ∀ j, i < j → ∀ σ x, F (D.replace j σ x) = F σ) (H : C(D.Row,ℝ)) :
    (∫ σ, F σ * H (D.row (i+1) σ) ∂(D.law n).toMeasure) =
      ∫ σ, F σ * D.after H (D.row i σ) ∂(D.law n).toMeasure := by
  let A : C(SpinConfiguration N,ℝ) :=
    ⟨fun σ => F σ * H (D.row (i+1) σ),F.continuous.mul (H.continuous.comp (D.continuous_row _))⟩
  let B : C(SpinConfiguration N,ℝ) :=
    ⟨fun σ => F σ * D.after H (D.row i σ),
      F.continuous.mul ((D.after H).continuous.comp (D.continuous_row _))⟩
  refine (D.law_prefix hi A fun j hj σ x => ?_).trans
    ((D.integrate_last i F (hF _ (Nat.lt_succ_self i)) (H.comp ⟨Prod.snd,continuous_snd⟩)).trans
      (D.law_prefix (Nat.le_of_succ_le hi) B fun j hj σ x => ?_).symm)
  · simp only [A,ContinuousMap.coe_mk,hF j (by omega),D.row_replace (Nat.ne_of_lt hj)]
  · simp only [B,ContinuousMap.coe_mk,hF j hj,D.row_replace (Nat.ne_of_lt hj)]

variable {x : Site} {n : ℕ} {F H : C(SpinConfiguration N,ℝ)}

theorem root_index (k : Fin 3) (hx : x ∈ box n) :
    ∃ i : ℕ, i + 1 ≤ 2 * (2*n+1) ∧ x k + 0 = -((2*n+1 : ℕ) : ℤ) + i := by
  have hk := (PhaseDiagram.Pressure.box_mem_iff _ _).mp hx k
  exact ⟨(x k + (2*n+1 : ℕ)).toNat,by omega,by omega⟩

/-- A reading of the layer of the root has the same mean in the chain. -/
theorem integral_root (k : Fin 3) (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (hz : IsGibbsState 0 ρ) (hx : x ∈ box n)
    (hF : DependsOn (⇑F) (strip k (2*n+1) x 0)) :
    (∫ σ, F (shift x σ) ∂(approximation k (2*n) ht hg hz).toMeasure) = ∫ σ, F σ ∂μ.toMeasure := by
  obtain ⟨i,hi,h₀⟩ := root_index k hx
  obtain ⟨T,hT⟩ := factor_strip k (2*n+1) ht hg hz h₀ F hF
  refine Eq.trans ?_ (integral_at_root ht x F.continuous).symm
  simp only [hT]
  exact (cubeStack k (2*n+1) ht hg hz).law_row (by omega) T

theorem root_step (k : Fin 3) (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (hz : IsGibbsState 0 ρ) (hx : x ∈ box n) (hF : DependsOn (⇑F) {y : Site | y k ≤ 0})
    (hH : DependsOn (⇑H) (strip k (2*n+1) x 1)) :
    ∃ A : C(SpinConfiguration N,ℝ), DependsOn (⇑A) (strip k (2*n+1) x 0) ∧
      μ.toMeasure[⇑H | observed N (strip k (2*n+1) x 0)] =ᵐ[μ.toMeasure] A ∧
      (∫ σ, F (shift x σ) * H (shift x σ) ∂(approximation k (2*n) ht hg hz).toMeasure) =
        ∫ σ, F (shift x σ) * A (shift x σ) ∂(approximation k (2*n) ht hg hz).toMeasure := by
  let R := 2*n+1
  let D := cubeStack k R ht hg hz
  obtain ⟨i,hi,h₀⟩ := root_index k hx
  have h₁ : x k + 1 = -(R : ℤ) + ↑(i+1 : ℕ) := by unfold R; omega
  obtain ⟨C,hC⟩ := factor_strip k R ht hg hz h₁ H hH
  have hle : i ≤ 2*R := by unfold R; omega
  let A : C(SpinConfiguration N,ℝ) := ⟨fun σ => D.after C (D.row i (shift (-x) σ)),
    (D.after C).continuous.comp ((D.continuous_row i).comp (continuous_shift (-x)))⟩
  refine ⟨A,depends_strip k R ht hg hz h₀ hle (D.after C),?_,?_⟩
  · refine condExp_strip k ht hg hz h₀ hle H (D.after C) ?_
    dsimp only
    intro T
    simp only [hC]
    exact D.integral_after i C T
  · simp only [A,ContinuousMap.coe_mk,unshift,hC]
    refine law_last D (n := 2*(2*n+1)) hi (F.comp ⟨shift x,continuous_shift x⟩) ?_ C
    intro j hj σ y
    apply hF
    intro z hzk
    have hn : x + z ∉ move (D.offset j) D.B := by
      intro hm
      obtain ⟨w,hw,he⟩ := Finset.mem_map.mp hm
      change D.offset j + w = x + z at he
      have hq := D.height j ⟨w,hw⟩
      rw [add_comm,he] at hq
      have hb : D.bottom = -(R : ℤ) := rfl
      have hd : D.k = k := rfl
      rw [hb,hd,Pi.add_apply] at hq
      have : z k ≤ 0 := hzk
      omega
    exact dite_eq_right hn

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov
end
