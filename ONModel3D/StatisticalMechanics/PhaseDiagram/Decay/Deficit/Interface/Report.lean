module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Base.Report
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Source

/-! The statements on finite trees of binary reports which the closing step uses,
section 二 of research/phase-diagram/work/deficit.md. They do not depend on the model. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open MeasureTheory

variable {V Ω : Type} [MeasurableSpace Ω]

/-- Finitely many measurable signals bounded by one. -/
structure Signal (q : V → Ω → ℝ) : Prop where
  measurable : ∀ x, Measurable (q x)
  bounded : ∀ x ω, |q x ω| ≤ 1

/-- A bounded measurable reading. -/
def Tame (F : Ω → ℝ) : Prop := Measurable F ∧ ∃ B : ℝ, ∀ ω, |F ω| ≤ B

/-- The reports given a configuration have total mass one, also after the first reports. -/
def Posterior : Prop :=
  ∀ {V Ω : Type} [MeasurableSpace Ω] {K : ℕ} (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ], Signal q → ∀ F : Ω → ℝ, Tame F →
      (P.total q μ fun _ => F) = ∫ ω, F ω ∂μ ∧
        ∀ (k : ℕ) (ξ : Record K), P.cond q μ k (fun _ => F) ξ =
          (∫ ω, F ω * P.like q k ξ ω ∂μ) / ∫ ω, P.like q k ξ ω ∂μ

/-- The decrease of a covariance pays for the product of the two responses, when they have
the same sign. -/
def Budget : Prop :=
  ∀ {V Ω : Type} [MeasurableSpace Ω] {K : ℕ} (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ], Signal q → ∀ F G : Ω → ℝ, Tame F → Tame G →
      (∀ (k : Fin K) ξ, 0 ≤ P.cov q μ k F (q (P.site k)) ξ * P.cov q μ k G (q (P.site k)) ξ) →
      (∀ ξ, 0 ≤ P.cov q μ K F G ξ) →
        P.mean q μ (fun ξ => ∑ k : Fin K, P.gain k ξ ^ 2 *
          (P.cov q μ k F (q (P.site k)) ξ * P.cov q μ k G (q (P.site k)) ξ)) ≤ link μ F G

/-- The responses of one reading, each site at its own time, paid by the covariances of
the signals. The reading may use the whole record. -/
def Mass : Prop :=
  ∀ {V Ω : Type} [Fintype V] [MeasurableSpace Ω] {K : ℕ} (P : Protocol V K) (q : V → Ω → ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ], Signal q →
      (∀ k x y ξ, 0 ≤ P.cov q μ k (q x) (q y) ξ) →
        ∀ F : Record K → Ω → ℝ, (∀ ξ, Tame (F ξ)) → ∀ κ : V → ℕ, (∀ x, κ x ≤ K) →
          ∑ x, P.mean q μ (fun ξ => |P.cond q μ (κ x) (fun ξ' ω => F ξ' ω * q x ω) ξ -
              P.cond q μ (κ x) F ξ * P.cond q μ (κ x) (fun _ => q x) ξ|) ≤
            Real.sqrt (P.total q μ fun ξ ω => F ξ ω ^ 2) *
              Real.sqrt (∑ x, ∑ y, link μ (q x) (q y))

/-- A protocol which reads each site `m` times, a kept event `G` and an indicator `α` of
the steps before the common stopping time, such that the kept responses of `T` stay close to
their initial values. The constants: `Y` unit, `τ` strength, `c` active proportion, `δ` lost
mass, `M` bound of `T`, `ε` mean square error. -/
structure Stable [Fintype V] {K : ℕ} (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω)
    (T : Fin 2 → Ω → ℝ) (G : Record K → Ω → ℝ) (α : Fin K → Record K → ℝ) (m : ℕ)
    (step : V × Fin m ≃ Fin K) (Y τ c δ M ε : ℝ) : Prop where
  positive : 0 < m
  site : ∀ x t, P.site (step (x, t)) = x
  indicator : ∀ ξ ω, G ξ ω = 0 ∨ G ξ ω = 1
  measurable : ∀ ξ, Measurable (G ξ)
  alive : ∀ k ξ, α k ξ = 0 ∨ α k ξ = 1
  known : ∀ k, Known k.val (α k)
  gain : ∀ k ξ, P.gain k ξ ^ 2 ≤ τ / (Y * m)
  clock : c * τ * Fintype.card V / Y ≤ P.mean q μ fun ξ => ∑ k, α k ξ * P.gain k ξ ^ 2
  lost : (P.total q μ fun ξ ω => 1 - G ξ ω) ≤ δ
  bound : ∀ a ξ ω, G ξ ω = 1 → |T a ω| ≤ M
  half : ∀ k ξ, α k ξ = 1 → 1/2 ≤ P.cond q μ k G ξ
  stable : ∀ a, (∑ k : Fin K, P.mean q μ fun ξ => α k ξ *
    (P.keptCov q μ G k (T a) (q (P.site k)) ξ -
      P.keptCov q μ G 0 (T a) (q (P.site k)) ξ) ^ 2) / m ≤ ε

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end
