module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Outside
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Predict.Rotation
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Sign.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Slope.Result
import Mathlib.Tactic.Linarith

/-! The rough cut has its budget for every law of the random set with small
local jumps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut

open Filter MeasureTheory
open Mark (Axes)
open Color (shade Disintegrates)
open Markov (level lower)
open scoped Topology ENNReal

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The budget of one window, for a given weight and given bounds of its constants. -/
theorem exists_isBudget (hβ : 0 < β) (h : IsPhase β ν) (hd : Disintegrates β 0 E ν)
    (hs : SignDecay β E ν) {w : ℝ → ℕ → Finset Site → ℝ}
    (hw : ∀ ε ∈ Set.Ioo (0:ℝ) (1/4), ∀ᶠ R in atTop, IsMixture (extent R) (inset ε R) (w ε R))
    {CJ CD C Cf : ℝ} {p : ℕ} (hCJ : 0 ≤ CJ) (hj : ∀ ε ∈ Set.Ioo (0:ℝ) (1/4), ∀ᶠ R : ℕ in atTop,
      ∀ (W : Finset Site → ℝ) (ω : ℝ),
        (∀ S T, inner (extent R) (inset ε R) ⊆ S → S ⊆ T → T ⊆ outer (extent R) → W S ≤ W T) →
        W (outer (extent R)) - W (inner (extent R) (inset ε R)) ≤ ω →
        ∀ j : ℕ, (2:ℝ) ^ j ≤ (R:ℝ) ^ (1/8 : ℝ) →
          ∑ x ∈ box (2 * extent R), jump (extent R) (w ε R) W x (2 * 2 ^ j) ^ 2 ≤
            CJ * (2 ^ j) ^ p * ω / (ε * R) ^ 2)
    (hCD : 0 ≤ CD) (hturn : ∀ (E : Axes N) (S : Finset Site) (F : SpinConfiguration N → ℝ),
      Continuous F → DependsOn F ((S : Set Site)ᶜ) → IsTurn β E ν CD S F (turn β E ν CD F S))
    {K : Site → SpinConfiguration N → ℝ} (hK : IsWeight E ν K) (hC : 0 ≤ C)
    (hb : ∀ᵐ η ∂(shade E ν).toMeasure, IsSignBound β E (p + 121) C K η)
    {F : ℕ → SpinConfiguration N → ℝ} (hCf : 1 ≤ Cf)
    (hgood : ∀ ε ∈ Set.Ioo (0:ℝ) (1/4), ∀ᶠ R in atTop, IsGood ν (F R) Cf ε R) :
    ∃ B : ℝ, Cf ≤ B ∧ ∀ ε ∈ Set.Ioo (0:ℝ) (1/4), IsBudget β E ν K (w ε) ε B F
      fun R => slope β E (rough β ν (extent R) (w ε R) (F R))
        (blend (extent R) (w ε R) (turn β E ν CD (F R))) := by
  have hsign := Sign.hasSignWeight hβ.le hs
  obtain ⟨B, hB, hbudget⟩ := exists_budget (w := w) (Δ := turn β E ν CD) (isReading_score hβ.le) hβ.le
    h.gibbs hd hCD (fun S F hF hS => (hturn E S F hF hS).toIsLoose) hw hCJ hj hK.measurable hK.one_le hC hb le_rfl hCf hgood
  refine ⟨max Cf B, le_max_left _ _, fun ε hε => ⟨?_, ?_, ?_, fun P => ?_⟩⟩
  · filter_upwards [hgood ε hε, hw ε hε] with R hg hm
    obtain ⟨a1, a2, a3, a4, a5⟩ := (hg.setting (Δ := turn β E ν CD)
      (fun S F hF hS => (hturn E S F hF hS).toIsLoose) hm).smooth
        fun S hS => (hturn E S (F R) hg.continuous (hg.exterior hS)).deriv
    exact hasSlope hβ.le hs _ _ _ a1 a2 a3 a4 a5
  · filter_upwards [hgood ε hε, hw ε hε] with R hg hm
    have hl : DependsOn (F R) (lower 0 0) := hg.left.mono fun x hx => by
      have h0 : x 0 < 0 := hx
      exact h0.le
    exact ((hg.setting (Δ := turn β E ν CD) (fun S F hF hS => (hturn E S F hF hS).toIsLoose)
      hm).close hβ h hl hg.spread).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1.le)
  · filter_upwards [hbudget ε hε] with R hR
    refine hR.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_max_right _ _) ?_))
    exact mul_nonneg hε.1.le (sq_nonneg _)
  · obtain ⟨K', hK', C', hC', hb'⟩ := hsign (P + 23)
    exact eventually_outside (Δ := turn β E ν CD) hβ.le h.stationary (isReading_score hβ.le)
      (fun S F hF hS => (hturn E S F hF hS).toIsLoose) hε.1 (hw ε hε) hK' hC' le_rfl hb' hCf
      (hgood ε hε)

theorem hasRoughCut_of_cutLaw (hβ : 0 < β) (h : IsPhase β ν) (hd : Disintegrates β 0 E ν)
    (hs : SignDecay β E ν) (hp : PatchBound ν) {w : ℝ → ℕ → Finset Site → ℝ}
    (hw : ∀ ε ∈ Set.Ioo (0:ℝ) (1/4), ∀ᶠ R in atTop, IsMixture (extent R) (inset ε R) (w ε R))
    (hj : HasLocalJumps w) : HasRoughCut β E ν := by
  obtain ⟨CJ, hCJ, p, hj⟩ := hj
  obtain ⟨CD, hCD, hturn⟩ := exists_turn (hasRotation h.gibbs)
  obtain ⟨K, hK, C, hC, hb⟩ := Sign.hasSignWeight hβ.le hs (p + 121)
  refine ⟨w, K, hw, hK, fun F hF => ?_⟩
  obtain ⟨Cf, hCf, hgood⟩ := exists_good hβ h hp hF
  obtain ⟨B, -, hB⟩ := exists_isBudget hβ h hd hs hw hCJ hj hCD hturn hK hC hb hCf hgood
  exact ⟨B, fun ε hε => ⟨_, hB ε hε⟩⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut
end
