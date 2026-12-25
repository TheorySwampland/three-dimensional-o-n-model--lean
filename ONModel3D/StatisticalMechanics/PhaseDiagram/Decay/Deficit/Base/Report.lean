module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.Fintype.Pi

/-! Finite trees of adaptive binary reports, the discrete form of the clocks in
non-gaussianity/positive/active.md. The configuration has the law `μ`, step `k`
reads the signal at `site k` with a gain which depends on the earlier reports only.
Definitions only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open MeasureTheory

/-- The sign of a binary report. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- The records of `K` binary reports. -/
abbrev Record (K : ℕ) : Type := Fin K → Bool

/-- Two records agree on the first `k` reports. -/
def Same {K : ℕ} (k : ℕ) (ξ ξ' : Record K) : Prop := ∀ l : Fin K, l.val < k → ξ l = ξ' l

/-- A quantity known after the first `k` reports. -/
def Known {K : ℕ} {A : Type} (k : ℕ) (X : Record K → A) : Prop := ∀ ξ ξ', Same k ξ ξ' → X ξ = X ξ'

/-- A finite sequence of readings. The order of the sites is fixed, the gains
are adapted to the record. -/
structure Protocol (V : Type) (K : ℕ) where
  site : Fin K → V
  gain : Fin K → Record K → ℝ
  nonneg : ∀ k ξ, 0 ≤ gain k ξ
  le_half : ∀ k ξ, gain k ξ ≤ 1/2
  adapted : ∀ k : Fin K, Known k.val (gain k)

variable {V Ω : Type} {K : ℕ} [MeasurableSpace Ω]

/-- The likelihood of the first `k` reports. -/
def Protocol.like (P : Protocol V K) (q : V → Ω → ℝ) (k : ℕ) (ξ : Record K) (ω : Ω) : ℝ :=
  ∏ l : Fin K with l.val < k, (1 + P.gain l ξ * sign (ξ l) * q (P.site l) ω)

/-- The mean of a function of the record and the configuration. -/
def Protocol.total (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω)
    (Φ : Record K → Ω → ℝ) : ℝ :=
  (∑ ξ, ∫ ω, Φ ξ ω * P.like q K ξ ω ∂μ) / 2^K

/-- The mean of a function of the record. -/
def Protocol.mean (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (X : Record K → ℝ) : ℝ :=
  P.total q μ fun ξ _ => X ξ

open scoped Classical in
/-- The conditional mean given the first `k` reports. It is allowed to use later reports. -/
def Protocol.cond (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (k : ℕ)
    (Φ : Record K → Ω → ℝ) (ξ : Record K) : ℝ :=
  (∑ ξ' with Same k ξ ξ', ∫ ω, Φ ξ' ω * P.like q K ξ' ω ∂μ) /
    ∑ ξ' with Same k ξ ξ', ∫ ω, P.like q K ξ' ω ∂μ

/-- The covariance of two functions given the first `k` reports. -/
def Protocol.cov (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (k : ℕ) (F G : Ω → ℝ)
    (ξ : Record K) : ℝ :=
  P.cond q μ k (fun _ ω => F ω * G ω) ξ -
    P.cond q μ k (fun _ => F) ξ * P.cond q μ k (fun _ => G) ξ

/-- The conditional mean given the first `k` reports and the kept event `G`, an
indicator which may use the whole record. -/
def Protocol.kept (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (G : Record K → Ω → ℝ)
    (k : ℕ) (Φ : Record K → Ω → ℝ) (ξ : Record K) : ℝ :=
  P.cond q μ k (fun ξ' ω => G ξ' ω * Φ ξ' ω) ξ / P.cond q μ k G ξ

/-- The covariance given the first `k` reports and the kept event. -/
def Protocol.keptCov (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (G : Record K → Ω → ℝ)
    (k : ℕ) (F H : Ω → ℝ) (ξ : Record K) : ℝ :=
  P.kept q μ G k (fun _ ω => F ω * H ω) ξ -
    P.kept q μ G k (fun _ => F) ξ * P.kept q μ G k (fun _ => H) ξ

/-- The moment norm of a function of the record. -/
def Protocol.norm (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (p : ℝ)
    (X : Record K → ℝ) : ℝ :=
  (P.mean q μ fun ξ => |X ξ| ^ p) ^ (1/p)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end
