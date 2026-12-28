module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Damage.Horizon
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Margin.Result

/-! Choose the reserve horizon and the lower scale threshold before
specifying the graph. The graph comparison only needs the initial
radii. All radii produced by an earlier cut inherit the required
local completeness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Stage

open MeasureTheory NonGaussian Budget Height Bridge Filter
open Height.Local (outerRecord)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ c ε r : ℝ}
    {k₀ k : ℕ}

/-- Earlier screens need only carry a positive fraction of the local mass.
The defect hypothesis is used at the current endpoint. -/
theorem recovery_on {W : ℕ → Prop}
    (hν : IsFreeBoundaryState betaChi ν) (hq : Long.Profile.Quiet ν W)
    (hρ : 0 ≤ ρ) (hu : ρ < 3) (h₀ : 0 < k₀) (hk : 0 < k)
    (hr : 0 ≤ r) (hr' : r < 1) (hc : 0 < c) (he : 0 < ε) :
    ∃ m R : ℕ, ∀ v ≥ R, W v → outerRecord ν v →
    ∃ δ > (0:ℝ), ∀ {I E Ω : Type} [MeasurableSpace Ω] [Fintype I] [Fintype E] [DecidableEq I]
      (z : Stage I E Ω) (P : Site → I), z.rate = r → 17 ≤ z.K →
      ∀ {X : ℕ → ℝ} {η : ℝ} {J N : ℕ} {l : List Segment},
      Admissible X η k₀ k J N l → ∀ (i : ℕ) (hi : i < l.length), m ≤ i →
        l[i].v = v → (z.atIndex l i hi).Valid →
        (z.atIndex l (i-m) (by omega)).Valid →
        (z.atIndex l (i-m) (by omega)).Full c →
        (z.atIndex l i hi).Guarded P ν (depths m k₀ k) δ →
        (z.atIndex l i hi).Recovered ν ρ ε := by
  let γ := (r + 1) / 2
  have hg : r < γ := by unfold γ; linarith only [hr']
  exact recovery_of_estimate hν h₀ hk hr hg hc he
    (Margin.price_after_on hν hq hρ hu (show γ < 1 by unfold γ; linarith only [hr']))

open StatisticalMechanics PhaseDiagram
open PhaseDiagram.Threshold (Side Cube)
open NonGaussian.Threshold (free_at_chi)

/-- A common side bound suffices for every origin and every list of
segments with outer scale bounded by the chosen horizon. -/
theorem periodic_recovery_on {W : ℕ → Prop} (hq : Long.Profile.Quiet (XY.freeState betaChi) W)
    (hρ : 0 ≤ ρ) (hu : ρ < 3) (h₀ : 0 < k₀) (hk : 0 < k)
    (hr : 0 ≤ r) (hr' : r < 1) (hc : 0 < c) (he : 0 < ε) :
    ∃ m R : ℕ, ∀ N : ℕ, ∀ᶠ P : Side in atTop, ∀ {Ω : Type} [MeasurableSpace Ω]
      (z : Stage (Cube P) (Susceptibility.Torus.Edge P) Ω), z.graph = Region.graph P → z.initial ≤ 1 →
      z.rate = r → 17 ≤ z.K → ∀ {η : ℝ} {J : ℕ} {l : List Segment},
      0 ≤ η → Admissible (dyadicLog (boxSum (XY.freeState betaChi))) η k₀ k J N l →
      ∀ (i : ℕ) (hi : i < l.length), m ≤ i → R ≤ l[i].v → W l[i].v →
        (z.atIndex l i hi).Valid → (z.atIndex l (i-m) (by omega)).Valid →
        (z.atIndex l (i-m) (by omega)).Full c →
        ∀ o : Cube P, z.Intact o (2^(m*max k₀ k) * 2^l[i].v) →
        (z.atIndex l i hi).Recovered (XY.freeState betaChi) ρ ε := by
  let γ := (r + 1) / 2
  have hg : r < γ := by unfold γ; linarith only [hr']
  exact periodic_recovery_of_estimate h₀ hk hr hg hc he
    (Margin.price_after_on free_at_chi hq hρ hu (show γ < 1 by unfold γ; linarith only [hr']))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Stage
