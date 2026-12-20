module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.Basic
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.Cost
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Unique

/-! A single periodic reference value works on the whole supporting face.
The two Gibbs components compared below can be dominated by different
maximizing laws, and they need not be stationary themselves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face

open Filter MeasureTheory
open scoped NNReal Topology
open QuantumFieldTheory.SpinField.Critical.Charge (Residual)
open QuantumFieldTheory.SpinField.Critical.Activation
  (Slot fieldState hasPressure le_meanError localError map_pr_eq pr quotient
    quotient_neighborhood quotient_windows window windows_eventual)

variable {N : ℕ+} {β : ℝ} {i j e : Fin N}
  {μ ν μ' ν' : ProbabilityMeasure (SpinConfiguration N)} {C D : ℝ≥0}

def Stable (β : ℝ) (e : Fin N) (F : C(SpinConfiguration N, ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (Λ A : Finset Site) (α : ℝ), A.Nonempty ∧
    ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsMaximal β e μ →
      ∑ a ∈ A, localError β Λ F α μ a ≤ A.card * ε

theorem stable (hij : i ≠ j) (hβ : 0 < β) (hei : e ≠ i) (hej : e ≠ j)
    (k : ℕ) (p : Fin k → Slot i j) (b : Fin k → Bool) : Stable β e (window p b) := by
  intro ε hε
  let a : Residual i j := ⟨e, hei, hej⟩
  obtain ⟨c, L, hc, hL, hb⟩ := hasPressure hij hβ a k
  let K := 2 ^ k * (1 + L + ((3 / 2 : ℝ) ^ k) ^ 2)
  have hK : 0 < K := by unfold K; positivity
  let δ := min c (ε / K)
  have hd : 0 < δ := lt_min hc (div_pos hε hK)
  have he : K * δ ≤ ε := (le_div_iff₀' hK).mp (min_le_right _ _)
  have hs : Tendsto (fun m : ℕ => m ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  obtain ⟨m, hm, ha, hr⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((hs.eventually (windows_eventual p)).and (eventual_errorTerm_sub β e hd))).exists
  let n := m ^ 2
  let h := 1 / (m : ℝ)
  have hh : 0 < h := by unfold h; positivity
  have ht : h ≤ 1 := div_le_self zero_le_one (by exact_mod_cast (show 1 ≤ m from hm))
  have hA : (box n).Nonempty := by
    rw [← Finset.card_pos, Pressure.box_card]
    positivity
  refine ⟨box (2*n+1), box n, readings (fieldState β (quotient n) e h) (window p b), hA, ?_⟩
  intro ρ hρ
  refine (uniform_mean e _ (quotient_neighborhood n) _ p b ha hh ht hd
    hρ.coordinate hρ.stationary hρ.gibbs hr
    (fun d => hb (quotient n) (box n) p d (quotient_windows n) h δ hh ht hd
      (min_le_left _ _))).trans ?_
  exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)

theorem Stable.eq {F : C(SpinConfiguration N, ℝ)} (hs : Stable β e F)
    (hμ : IsMaximal β e μ) (hν : IsMaximal β e ν)
    (hm : IsGibbsState β μ') (hn : IsGibbsState β ν')
    (hc : μ'.toMeasure ≤ C • μ.toMeasure) (hd : ν'.toMeasure ≤ D • ν.toMeasure) :
    (∫ σ, F σ ∂μ'.toMeasure) = ∫ σ, F σ ∂ν'.toMeasure := by
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim := (ht.const_mul (C : ℝ)).add (ht.const_mul (D : ℝ))
  rw [mul_zero, mul_zero, add_zero] at hlim
  refine sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto hlim ?_))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨Λ, A, α, ha, hb⟩ := hs ε hε
  have h₁ := le_meanError hμ.stationary hc hm Λ F α ha (hb μ hμ)
  have h₂ := le_meanError hν.stationary hd hn Λ F α ha (hb ν hν)
  refine (abs_sub_le _ α _).trans (add_le_add h₁ ?_)
  rwa [abs_sub_comm]

theorem projected_eq (hij : i ≠ j) (hβ : 0 < β) (hei : e ≠ i) (hej : e ≠ j)
    (hμ : IsMaximal β e μ) (hν : IsMaximal β e ν)
    (hm : IsGibbsState β μ') (hn : IsGibbsState β ν')
    (hc : μ'.toMeasure ≤ C • μ.toMeasure) (hd : ν'.toMeasure ≤ D • ν.toMeasure) :
    μ'.toMeasure.map (pr i j) = ν'.toMeasure.map (pr i j) :=
  map_pr_eq fun k p b => (stable hij hβ hei hej k p b).eq hμ hν hm hn hc hd

theorem stationary_projected_eq (hij : i ≠ j) (hβ : 0 < β) (hei : e ≠ i) (hej : e ≠ j)
    (hμ : IsMaximal β e μ) (hν : IsMaximal β e ν) :
    μ.toMeasure.map (pr i j) = ν.toMeasure.map (pr i j) :=
  projected_eq hij hβ hei hej hμ hν hμ.gibbs hν.gibbs
    (C := 1) (D := 1) (by simp) (by simp)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face
