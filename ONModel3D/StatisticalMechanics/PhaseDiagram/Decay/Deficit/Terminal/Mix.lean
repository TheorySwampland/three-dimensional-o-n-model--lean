module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Subspace
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Third

/-! The mixed table before undoing the polynomial projections. Each exceptional
slot is a separate input, even if some sites are admissible in both regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open MeasureTheory Finset

variable {N : ℕ+} {k : ℕ} {Ω : Type}

/-- The table Y of slow/fold.md (7). The vector U consists of the projected
readings on the ordinary region and vanishes in each exceptional slot. -/
def mixedTable (E₀ E : (Ω → ℝ) → ℝ) (Q U : Site → Ω → ℝ) (T : Finset (Fin k))
    (x : Fin k → Site) : Ω → ℝ :=
  let V := fun a => if a ∈ T then 0 else U (x a)
  Tensor.corrected (Tensor.cumulant E₀ fun a => Q (x a) - V a)
    fun a σ => Q (x a) σ - E (V a)

/-- The coefficients of the exponent which changes Y to Z in (7). -/
def correction (E₀ E : (Ω → ℝ) → ℝ) (Q U : Site → Ω → ℝ) (T : Finset (Fin k))
    (x : Fin k → Site) : ℝ :=
  let V := fun a => if a ∈ T then 0 else U (x a)
  Tensor.cumulant E₀ (fun a => Q (x a) - V a) univ - Tensor.joint E₀ Q x +
    (if k = 1 then (∏ a, E (V a)) - ∏ a, E (Q (x a)) else 0)

/-- Square sum on ordinary and exceptional slots of the enlarged box. -/
def area (A : ℝ) (R r : ℕ) (p : ℤ) (T : Finset (Fin k)) (f : (Fin k → Site) → ℝ) : ℝ :=
  Real.sqrt (∑ x ∈ Fintype.piFinset (fun a => zone A R r p (a ∈ T)), f x ^ 2)

/-- The input of the change from the mixed estimate to the unprojected one. -/
structure Mix (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (A : ℝ) (R r : ℕ) (p : ℤ) (C : ℝ)
    (E F : (SpinConfiguration N → ℝ) → ℝ) (U : Site → SpinConfiguration N → ℝ) : Prop where
  mixed : ∀ k, 1 ≤ k → k ≤ 2*r → ∀ T : Finset (Fin k),
    area A R r p T (fun x => F (mixedTable (state ν.toMeasure) E (signalAt i j ν R) U T x)) ≤
      2^k * (r:ℝ)^(0.29 * k + 0.001 * r + C * T.card)
  one : area A R r p (∅ : Finset (Fin 1))
    (correction (state ν.toMeasure) E (signalAt i j ν R) U ∅) ≤ 1
  two : area A R r p (∅ : Finset (Fin 2))
    (correction (state ν.toMeasure) E (signalAt i j ν R) U ∅) ≤ (r:ℝ)^(0.01:ℝ)
  top : Table.Symmetric.OpBound (0 : Fin 2) (fun x : Fin 2 → ↥(zone A R r p False) =>
    correction (state ν.toMeasure) E (signalAt i j ν R) U ∅ fun a => (x a).val)
    ((r:ℝ)^(-200:ℝ))
  three : area A R r p (∅ : Finset (Fin 3))
    (correction (state ν.toMeasure) E (signalAt i j ν R) U ∅) ≤ (r:ℝ)^(-50:ℝ)
  exception : ∀ k, 1 ≤ k → k ≤ 3 → ∀ T : Finset (Fin k), T.Nonempty →
    area A R r p T (correction (state ν.toMeasure) E (signalAt i j ν R) U T) ≤
      (r:ℝ)^(C * T.card)
  high : ∀ k, 4 ≤ k → k ≤ 2*r → ∀ T : Finset (Fin k),
    area A R r p T (correction (state ν.toMeasure) E (signalAt i j ν R) U T) ≤
      (r:ℝ)^(-50 * k + C * T.card)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
