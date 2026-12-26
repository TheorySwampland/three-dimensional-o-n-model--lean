module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Reply.Estimate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Reply

/-! For fixed volume, take the number of reports large uniformly in
the slab. There are only finitely many underlying sets of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live

open MeasureTheory Matrix Finset Ladder Report Filter
open Schatten (norm)
open scoped Classical

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {R K m : ℕ} {s w c cost σ δ : ℝ} {τ a : ℝ}

/-- Within a fixed set of sites the bounded initial triple and the two
error terms only need a finite lower bound on the number of reports. -/
structure Enough (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (U : Finset Site)
    (R m : ℕ) (τ a δ σ : ℝ) : Prop where
  step : ∀ k : Level R, √(4 / m) *
    norm 2 (Matrix.of fun (x : ↥U) (y : ↥U × ↥U) => zero i j ν R U ![x,y.1,y.2]) ≤
      a/100 * level k
  change : ∀ {K : ℕ} {T : Walk ν.toMeasure K} (S : Low.Stop T)
    {Q : ↥U → SpinConfiguration N → ℝ} (hQ : ∀ x, Walk.Tame ν.toMeasure (Q x)),
    (∀ x ω, |Q x ω| ≤ 1) → ∀ ξ : Record K,
    ∑ k, Low.upTo (S.time ξ) k (T.push k ξ) ^ 2 ≤ 2 * ((Fintype.card ↥U:ℝ) + 2) →
    ∀ I : Mark R,
      √(4*τ / m * ((Fintype.card ↥U : ℝ)^2 * Low.moveTwo (S.path hQ ξ))) ≤ σ * I.size^δ ∧
      √(4*τ / m * ((Fintype.card ↥U : ℝ)^2 * Low.moveThree (S.path hQ ξ))) ≤ σ * I.size^δ

theorem eventually_enough (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (U : Finset Site)
    (R : ℕ) (hτ : 0 ≤ τ) (ha : 0 < a) (δ : ℝ) (hσ : 0 < σ) :
    ∀ᶠ m : ℕ in atTop, Enough i j ν U R m τ a δ σ := by
  obtain ⟨C,_,h⟩ := Low.Stop.change_small (μ := ν.toMeasure) (V := ↥U)
    (show (1:ℝ) ≤ 1 from le_rfl) (show 0 ≤ 4*τ by positivity)
    (show 0 ≤ 2 * ((Fintype.card ↥U:ℝ) + 2) by positivity)
  let M := Matrix.of fun (x : ↥U) (y : ↥U × ↥U) => zero i j ν R U ![x,y.1,y.2]
  have h₁ : ∀ᶠ m : ℕ in atTop, ∀ k : Level R, √(4 / m) * norm 2 M ≤ a/100 * level k := by
    rw [eventually_all]
    intro k
    have h₁ := (((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4).sqrt).mul_const
      (norm 2 M)
    simp only [mul_one_div,mul_zero,Real.sqrt_zero,zero_mul] at h₁
    exact h₁.eventually_le_const (mul_pos (by positivity) (level_pos k))
  have h₂ : ∀ᶠ m : ℕ in atTop, ∀ I : Mark R,
      C * Fintype.card ↥U / √m ≤ σ * I.size^δ := by
    rw [eventually_all]
    intro I
    have ht := (tendsto_const_nhds (x := C * Fintype.card ↥U)).div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    exact ht.eventually_le_const (mul_pos hσ (Real.rpow_pos_of_pos I.size_pos _))
  filter_upwards [h₁,h₂] with m hs ht
  refine ⟨hs,fun {K T} S {Q} hQ hb ξ he I => ?_⟩
  obtain ⟨hp,hq⟩ := h S hQ hb he m (Fintype.card ↥U)
  exact ⟨hp.trans (ht I),hq.trans (ht I)⟩

/-- The minimum number of reports is chosen before the face location. -/
def Many (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R m : ℕ)
    (w τ a δ σ : ℝ) : Prop :=
  ∀ s ≤ (1:ℝ), Enough i j ν (slab s w R) R m τ a δ σ

theorem eventually_many (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (w : ℝ) (hτ : 0 ≤ τ) (ha : 0 < a) (δ : ℝ) (hσ : 0 < σ) :
    ∀ᶠ m : ℕ in atTop, Many i j ν R m w τ a δ σ := by
  have h : ∀ᶠ m : ℕ in atTop, ∀ U ∈ (slab 1 w R).powerset,
      Enough i j ν U R m τ a δ σ :=
    (eventually_all_finset _).mpr fun U _ => eventually_enough i j ν U R hτ ha δ hσ
  exact h.mono fun _ hm s hs => hm _ (mem_powerset.mpr (slab_mono hs le_rfl))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live
end
