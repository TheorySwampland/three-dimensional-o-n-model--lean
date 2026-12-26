module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Local.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Shape.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Low.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Parameter

/-! Simultaneous control of the density changes at a single good report history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Report Deficit.Subspace Filter

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {A J C M U T : ℝ} {R r : ℕ} {p : ℤ}
  {E F : (SpinConfiguration N → ℝ) → ℝ}

theorem Projected.larger (h : Projected i j ν A R r p J E F) (hr : 1 ≤ r) (hj : J ≤ C) :
    Projected i j ν A R r p C E F := by
  intro k hk hk' X
  exact (h k hk hk' X).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr)
    (add_le_add_right (mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg _)) _))

/-- On the intersection of good events the conclusions hold for every choice
of density, suborder and marked band. -/
theorem stable (h : Setting β ν i j) (hC : C ≤ M) (hT : T ≤ M)
    (hU : 0 ≤ U) (hM : 3*(12*C+U+8)+1 ≤ M) :
    ∀ᶠ r : ℕ in atTop, ∀ {R K L a b : ℕ} {A J s w : ℝ} {p : ℤ}
      {P : Protocol ↥(slab s w R) K} {ζ : Record K → SpinConfiguration N → ℝ}
      {ξ : Record K},
      1 ≤ unit i j ν R → Region s w A R r p → Prior i j ν A C R r →
      Screened P (signal i j _) (past N p) b ζ →
      Far.Absorbs (slab s w R) A (3*Center.pay M) L R r p →
      (∀ l, a ≤ l → l ≤ b → Projected i j ν A R r p J
        (after P (signal i j _) ν.toMeasure l ξ)
        (passing P (signal i j _) ν.toMeasure l ξ ζ)) →
      (∀ l ≤ b, let E := after P (signal i j _) ν.toMeasure l ξ
                let F := passing P (signal i j _) ν.toMeasure l ξ ζ
                Projected i j ν A R r p (max J 0) E F →
                Distinct i j ν A R r p (slab s w R) T E F) →
      (∀ l ≤ K, budget P i j ν A R r 500 p l ξ ≤ (r:ℝ)^U) →
      Stable i j ν P A L R r p a b ζ ξ := by
  filter_upwards [Correction.late,Screen.late_power 32000
    (by norm_num : (0.34:ℝ) < 0.35),Screen.late_power 2
    (by norm_num : (0:ℝ) < 0.01)] with r hc he he'
  intro R K L a b A J s w p P ζ ξ hY hh hz hs ha hp ht hb
    l hl hl' f hf H F p₀ h₀ hlow
  let E := after P (signal i j _) ν.toMeasure l ξ
  have hq := hs.signal.regular ν.toMeasure
  have hx := hp l hl hl'
  have hd := ht l hl' (hx.larger hh.order (le_max_left _ _))
  have hband := Correction.record h hY hh hz hs hl' (by norm_num : 1 ≤ 500)
    hf (hb l (hl'.trans hs.stop)) hU
  obtain ⟨ho,hlow'⟩ := hc h hY hh hz hs.toWeight hf hx h₀ hlow
  have hi : Center.Input i j ν s w A M R r p E H F :=
    ⟨(Growth.reflected h.state).1,hh,Center.larger_prior hz hh.order hC,
      Center.larger_marked hd hh.order hT,Center.larger_bands hband hh.order hM,
      ho,hlow',passing_linear h hY hs.toWeight,passing_zero hq,
      Contract.passing_mass hq hs.toWeight⟩
  have hF : Far.Positive ν.toMeasure F := Far.passing_pos hq hs.toWeight
  have hco : 32*Center.cost r ≤ (r:ℝ)^(0.35:ℝ) := by
    unfold Center.cost
    rw [← mul_assoc,show (32:ℝ)*1000 = 32000 by norm_num]
    exact he
  have h₂ : 2 ≤ (r:ℝ)^(0.01:ℝ) := by simpa using he'
  exact ⟨Far.power hi hF ha hco h₂,Far.opening hi hF ha hco h₂⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
