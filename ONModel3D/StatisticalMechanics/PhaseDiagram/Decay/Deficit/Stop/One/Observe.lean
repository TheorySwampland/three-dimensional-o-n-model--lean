module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Price

/-! The column for the kept protocol. Its rate is measured in units of the signal used
in the cumulant estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Report Ladder

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R K m : ℕ} {V : Finset Site} {P : Protocol ↥V K}
  {I : Type} {pass : I → Record K → SpinConfiguration N → ℝ}
  {g : ℕ → Record K → SpinConfiguration N → ℝ}
  (h : Keeping P (signal i j _) pass g) (hq : Regular (signal i j _) ν.toMeasure)
  (S : Low.Stop (h.walk hq)) {F : SpinConfiguration N → ℝ}

/-- Gain in the units of the signal. -/
def rate (P : Protocol ↥V K) (Y : ℝ) (k : Fin K) (ξ : Record K) := P.gain k ξ * Real.sqrt Y

theorem rate_nonneg (P : Protocol ↥V K) (Y : ℝ) (k : Fin K) (ξ : Record K) :
    0 ≤ rate P Y k ξ := mul_nonneg (P.nonneg k ξ) (Real.sqrt_nonneg _)

theorem rate_le {q : ↥V → SpinConfiguration N → ℝ} {step : ↥V × Fin m ≃ Fin K}
    {Y τ γ c C : ℝ} (h : Faces P q ν.toMeasure step R Y τ γ c C) (hy : 0 < Y)
    (k : Fin K) (ξ : Record K) :
    rate P Y k ξ ^ 2 ≤ τ/m := by
  rw [rate,mul_pow,Real.sq_sqrt hy.le]
  exact (mul_le_mul_of_nonneg_right (h.gain k ξ) hy.le).trans_eq (by
    rw [mul_comm Y,← div_div,div_mul_cancel₀ _ hy.ne'])

theorem raw_eq (hy : 0 < unit i j ν R) (k : Fin K) (ξ : Record K) (ω : SpinConfiguration N) :
    (h.walk hq).raw k ξ ω = rate P (unit i j ν R) k ξ * scaled i j ν R V (P.site k) ω := by
  change P.gain k ξ * amp i j (P.site k).val ω = _
  rw [rate,scaled,mul_assoc,mul_div_cancel₀ _ (Real.sqrt_pos.mpr hy).ne']

theorem scaled_le (hN : 2 ≤ N.val) (hij : i ≠ j) (hy : 1 ≤ unit i j ν R)
    (x : ↥V) (ω : SpinConfiguration N) : |scaled i j ν R V x ω| ≤ 1 := by
  rw [scaled,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_self (abs_nonneg _) (Real.one_le_sqrt.mpr hy) |>.trans
    ((signal_amp hN hij V).bounded x ω)

/-- All observations, including the bounded readings used in the two blocks, use this column. -/
def observe (hN : 2 ≤ N.val) (hij : i ≠ j) (hy : 0 < unit i j ν R)
    (hF : Walk.Tame ν.toMeasure F) (hf : ∀ ω, |F ω| ≤ 1) : Column S ↥V where
  Q := scaled i j ν R V
  F := F
  site := P.site
  γ := rate P (unit i j ν R)
  v := P.keepDrift (signal i j _) (g K)
  hQ := tame_scaled hN hij _ _
  hF := hF
  bounded := hf
  gain := rate_nonneg _ _
  hv := Joint.tame_shift h hq
  raw := raw_eq h hq hy
  signal := P.keptSignal_eq _ _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
