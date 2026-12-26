module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Power

/-! The total bill of the test intervals, after choosing the rank cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Filter Finset Ladder


variable {κ ζ D d δ A C U : ℝ} {n u : ℕ}

def trialCost (u : ℕ) (r : ℕ) := (r:ℝ)^(-exponent u)

/-- Sufficient room for all subintervals at this observation scale. -/
structure PaidAll (u n : ℕ) (κ A d D δ ζ C U : ℝ) : Prop where
  order : 2 ≤ firstOrder κ n
  cost : ∀ J, (∑ r ∈ Icc (firstOrder κ n) J, (r:ℝ)^(d+(3*A+12)) * rate u ζ r) ≤ fee n
  paid : ∀ r ≥ firstOrder κ n, Paid D δ (pairRadius κ n) r (trialCost u r)
  base : ∀ r ≥ firstOrder κ n, (2:ℝ)^level u r * trialCost u r ≤ 1
  jump : ∀ r ≥ firstOrder κ n, ∀ {V : Type} (Λ : Insert.Scale V), Λ.L = firstOrder κ n →
    Λ.v = pairRadius κ n → (2:ℝ)^level u r *
      (U * (r:ℝ)^3 * Lift.price Λ * trialCost u r * (1+C)^4) ≤ 1

theorem pay_all (hκ : 0 < κ) (A d D : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/1000)
    (hζ : 0 < ζ) (C : ℝ) (hU : 0 ≤ U) :
    ∃ u : ℕ, ∀ᶠ n : ℕ in atTop, PaidAll u n κ A d D δ ζ C U := by
  obtain ⟨x,hx⟩ := sum_pow hκ (d+(3*A+12)) 1
  let u := ⌈x/(ζ/8000)⌉₊
  have hu : x ≤ (u:ℝ) * (ζ/8000) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  obtain ⟨r₀,hr₀⟩ := (small_order D (exponent u)).exists_forall_of_atTop
  refine ⟨u,?_⟩
  filter_upwards [hx,(first_large hκ).eventually_ge_atTop 2,
    (first_large hκ).eventually_ge_atTop r₀,
    (first_large hκ).eventually_ge_atTop ⌈U*16^3*(1+C)^4⌉₊,order_floor hκ]
      with n h₁ h₂ h₃ h₄ h₅
  refine ⟨h₂,fun J => ?_,fun r hr => hr₀ r (h₃.trans hr) (h₅ r hr) hδ hδ',
    fun r hr => ?_,fun r hr V Λ hL hv => ?_⟩
  · specialize h₁ J
    rw [Nat.cast_one] at h₁
    exact (sum_le_sum (fun r hr => mul_le_mul_of_nonneg_left
      (rate_le (h₂.trans (mem_Icc.mp hr).1) hζ hu) (by positivity))).trans h₁
  · have h : 1 ≤ (r:ℝ) := by exact_mod_cast (one_le_two.trans (h₂.trans hr))
    exact le_trans (le_mul_of_one_le_right (by unfold trialCost; positivity) (one_le_pow₀ h))
      (level_price (h₂.trans hr) u)
  · have h₆ := insertion_le (r := r) (C := C) Λ (h₂.trans hr) (hL.trans_le hr)
      ((h₅ r hr).trans_eq hv.symm) hU ((Nat.le_ceil _).trans (Nat.cast_le.mpr (h₄.trans hr)))
    have h₇ := mul_le_mul_of_nonneg_left h₆ (show 0 ≤ (2:ℝ)^level u r * trialCost u r by
      unfold trialCost; positivity)
    exact (le_of_eq (by ring)).trans (h₇.trans (level_price (h₂.trans hr) u))

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {K J R m : ℕ} {s w : ℝ} {P : Report.Protocol ↥(slab s w R) K}
  {ι : Type} [Fintype ι] {𝒯 : Test i j ν R (firstOrder κ n) J A P ι}
  {g : ℕ → Report.Record K → SpinConfiguration N → ℝ}

theorem PaidAll.sum (h : PaidAll u n κ A d D δ ζ C U)
    (E : Setup 𝒯 g m (pairRadius κ n)) {e : ℝ} (hc : Cover 𝒯 d e)
    (step : ↥(slab s w R) × Fin m ≃ Fin K) :
    (∑ a : Setup.Index 𝒯 m, rate u ζ (𝒯.order a.1)) ≤ fee n :=
  (E.sum_order hc step (rate u ζ) (fun r => (rate_pos u ζ r).le)).trans (h.cost J)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
