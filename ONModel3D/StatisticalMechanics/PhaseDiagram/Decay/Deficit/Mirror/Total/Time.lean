module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Total.Allowance

/-! Compatible thresholds and positive orders for both splitting exponents. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Total

open Finset

open MeasureTheory Position Sampling
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site}
  {F : Finset (Fin f)} {S : Finset (Fin n)} {c : Fin 3}
  {l d J o m u q : ℕ} {s η P C L X Y : ℝ}

open Short
variable {β τ δ κ Q U V C' δ' : ℝ} {q' t : ℕ}

open Filter

structure Room (K : ℕ) (b τ ε X : ℝ) : Prop where
  depth : (Position.band K:ℝ) ≤ X^ε
  coarse : 24*(room K b:ℝ) ≤ X^τ
  pair : 24*(room K b:ℝ) ≤ X^ε
  fine : Source.gain * b ≤ X^ε

theorem threshold (hτ : 0 < τ) (he : 0 < ε) (K : ℕ) (b : ℝ) :
    ∃ N₀ : ℕ, ∀ X : ℝ, (N₀:ℝ) ≤ X → Room K b τ ε X := by
  have ht : ∀ᶠ X : ℝ in atTop, Room K b τ ε X := by
    filter_upwards [(tendsto_rpow_atTop he).eventually (eventually_ge_atTop (Position.band K:ℝ)),
      (tendsto_rpow_atTop hτ).eventually (eventually_ge_atTop (24*(room K b:ℝ))),
      (tendsto_rpow_atTop he).eventually (eventually_ge_atTop (24*(room K b:ℝ))),
      (tendsto_rpow_atTop he).eventually (eventually_ge_atTop (Source.gain*b))] with X h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  obtain ⟨v,hv⟩ := eventually_atTop.mp ht
  exact ⟨⌈v⌉₊,fun X hx => hv X ((Nat.le_ceil _).trans hx)⟩

theorem order (hτ : 0 < τ) (q : ℕ) : ∃ o ≥ (4:ℕ), 800*(q:ℝ) ≤ τ*o := by
  obtain ⟨o,ho⟩ := exists_nat_gt (max 4 (800*(q:ℝ)/τ))
  have h₁ := (le_max_left _ _).trans ho.le
  have h₂ := (div_le_iff₀ hτ).1 ((le_max_right _ _).trans ho.le)
  exact ⟨o,by exact_mod_cast h₁,by rwa [mul_comm τ]⟩

theorem enlarge {s' : ℝ} (h : Rough.Scales g W R s) (hs : s ≤ s') (hs' : s' ≤ 1) :
    Rough.Scales g W R s' :=
  ⟨h.g_one,h.w_one,h.le,h.nonneg.trans hs,hs',
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h.ratio (neg_le_neg hs))
      (Nat.cast_nonneg _)).trans h.gap⟩

theorem ratio {N₀ : ℕ} (h : Rough.Scales g W R s) (hn : N₀*W ≤ R) :
    (N₀:ℝ) ≤ R/W := by
  have hw : 0 < (W:ℝ) := by exact_mod_cast h.w_one
  exact (le_div_iff₀ hw).2 (by exact_mod_cast hn)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Total
end
