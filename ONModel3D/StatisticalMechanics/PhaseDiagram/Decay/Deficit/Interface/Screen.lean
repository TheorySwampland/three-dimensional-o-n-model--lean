module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Cumulant
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Stop
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Basic
public import ONModel3D.StatisticalMechanics.CenterPlane.Observed

/-! The clock which reads the slab face by face, the coarse coordinates and the screening of
their overlaps at the end of a short segment, module 八 of
research/phase-diagram/work/deficit.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open MeasureTheory

variable {N : ℕ+}

namespace Report

/-- The reports read the faces of the slab in their order, every face during one unit of time
which is divided into `m` phases. The gain is at most of the order of the strength `τ`, also
after multiplication with the sum of the covariances over a block of faces, and it keeps a
fixed part `c` of the strength in the mean. -/
structure Faces {S : Finset Site} {Ω : Type} [MeasurableSpace Ω] {K m : ℕ} (P : Protocol ↥S K)
    (q : ↥S → Ω → ℝ) (μ : Measure Ω) (step : ↥S × Fin m ≃ Fin K) (R : ℕ) (Y τ γ c C : ℝ) : Prop where
  positive : 0 < m
  site : ∀ x t, P.site (step (x, t)) = x
  face : ∀ x y t t', x.val 0 < y.val 0 → step (x, t) < step (y, t')
  phase : ∀ x y t t', x.val 0 = y.val 0 → t < t' → step (x, t) < step (y, t')
  gain : ∀ k ξ, P.gain k ξ ^ 2 ≤ τ / (Y * m)
  row : ∀ k ξ, ∀ v : ℝ, 1/R ≤ v → v ≤ 1 → P.gain k ξ ^ 2 * m *
    (∑ y : ↥S, if |((y.val 0 : ℝ) - (P.site k).val 0)| ≤ v * R then
      P.cov q μ k (q (P.site k)) (q y) ξ else 0) ≤ C * τ * v ^ γ
  active : ∀ k, c * τ / (Y * m) ≤ P.mean q μ fun ξ => P.gain k ξ ^ 2

/-- The time of a step: the face, and the proportion of its unit which has passed. -/
def time {S : Finset Site} {K m : ℕ} (step : ↥S × Fin m ≃ Fin K) (k : Fin K) : ℝ :=
  ((step.symm k).1.val 0 : ℝ) + ((step.symm k).2 : ℝ) / m

variable {V Ω : Type} [MeasurableSpace Ω] {K : ℕ}

/-- The mean over the later reports for a known configuration. -/
def Protocol.ahead (P : Protocol V K) (q : V → Ω → ℝ) (k : ℕ) (Φ : Record K → Ω → ℝ)
    (ξ : Record K) (ω : Ω) : ℝ :=
  (∑ ξ' ∈ block k ξ, Φ ξ' ω * P.like q K ξ' ω) / ∑ ξ' ∈ block k ξ, P.like q K ξ' ω

/-- The mean of a function of two configurations which are independent given the first `k`
reports. -/
def Protocol.pair (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (k : ℕ)
    (Φ : Record K → Ω → Record K → Ω → ℝ) (ξ : Record K) : ℝ :=
  P.cond q μ k (fun ξ₁ ω₁ => P.cond q μ k (fun ξ₂ ω₂ => Φ ξ₁ ω₁ ξ₂ ω₂) ξ) ξ

/-- Keeping the paths on which every test of a finite family passes: a decreasing indicator
which is known at its time and compares with the conditional probability of each test,
positive/companion.md (1). It does not depend on the model. -/
def Keep : Prop :=
  ∀ {V Ω : Type} [MeasurableSpace Ω] {K : ℕ} (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ], Signal q → ∀ (I : Type) [Fintype I]
      (ζ : I → Record K → Ω → ℝ) (g₀ : Ω → ℝ), Measurable g₀ → (∀ ω, g₀ ω = 0 ∨ g₀ ω = 1) →
        (∀ b ξ, Measurable (ζ b ξ)) → (∀ b ξ ω, ζ b ξ ω = 0 ∨ ζ b ξ ω = 1) →
          ∃ g : ℕ → Record K → Ω → ℝ, (∀ k ω, Known k fun ξ => g k ξ ω) ∧
            (∀ k ξ, Measurable (g k ξ)) ∧ (∀ k ξ ω, g k ξ ω = 0 ∨ g k ξ ω = 1) ∧
              (∀ k l ξ ω, k ≤ l → g l ξ ω ≤ g k ξ ω) ∧
                (∀ b k ξ ω, g k ξ ω ≤ 2 * P.ahead q k (ζ b) ξ ω) ∧
                  (∀ b ξ ω, g K ξ ω ≤ ζ b ξ ω) ∧ (∀ k ξ ω, g k ξ ω ≤ g₀ ω) ∧
                    (P.total q μ fun ξ ω => 1 - g K ξ ω) ≤
                      ∫ ω, (1 - g₀ ω) ∂μ + 2 * ∑ b, P.total q μ fun ξ ω => 1 - ζ b ξ ω

end Report

/-- A slab can be read face by face at every strength up to one, discovery/tilt/thin.md. -/
def FacesExist (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ γ > 0, ∃ η₁ > 0, ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ : ℝ, ∃ c > 0, ∃ C : ℝ, Late i j ν η C₀ fun R =>
    ∀ s w τ : ℝ, 0 < s → s ≤ 1 → 0 < w → w ≤ 1 → 0 < τ → τ ≤ 1 → ∀ m : ℕ, 0 < m →
      ∃ (K : ℕ) (P : Report.Protocol ↥(slab s w R) K) (step : ↥(slab s w R) × Fin m ≃ Fin K),
        Report.Faces P (signal i j _) ν.toMeasure step R (unit i j ν R) τ γ c C

/-- Coarse coordinates at the order `k`: orthonormal directions in finitely many layers. The
layer `l` has the relative thickness `width l` and cells of the relative side `side l`, which
is close to the thickness. Every site belongs to a bounded number of directions. -/
structure Coarse (S : Finset Site) (R k : ℕ) (A ε : ℝ) (B : ℕ) (I : Type) [Fintype I]
    (vec : I → ↥S → ℝ) (layer : I → Fin B) (width side : Fin B → ℝ) : Prop where
  width_ge : ∀ l, (k:ℝ)^(-A) ≤ width l
  width_le : ∀ l, width l ≤ 1
  side_ge : ∀ l, 1/R ≤ side l ∧ width l ^ (1+ε) ≤ side l
  side_le : ∀ l, side l ≤ max (1/(R:ℝ)) (width l)
  unit : ∀ a, ∑ x, vec a x ^ 2 = 1
  orthogonal : ∀ a b, a ≠ b → ∑ x, vec a x * vec b x = 0
  thin : ∀ l, ∃ t : ℤ, ∀ a, layer a = l → ∀ x, vec a x ≠ 0 →
    (t:ℝ) ≤ x.val 0 ∧ (x.val 0 : ℝ) ≤ t + A * (width l * R)
  cell : ∀ a, ∃ z : Site, ∀ x, vec a x ≠ 0 →
    ∀ c, (z c : ℝ) ≤ x.val c ∧ (x.val c : ℝ) ≤ z c + side (layer a) * R
  overlap : ∀ x l, (Finset.univ.filter fun a => layer a = l ∧ vec a x ≠ 0).card ≤ A
  count : ∀ l, ((Finset.univ.filter fun a => layer a = l).card : ℝ) ≤
    A * width l * side l ^ (-(3:ℝ))

/-- The coarse coordinates of a configuration. -/
def coarse (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) {S : Finset Site}
    {I : Type} (vec : I → ↥S → ℝ) (a : I) (σ : SpinConfiguration N) : ℝ :=
  ∑ x, vec a x * scaled i j ν R S x σ

/-- The spins on and behind a mirror. -/
@[instance_reducible] def past (N : ℕ+) (p : ℤ) : MeasurableSpace (SpinConfiguration N) :=
  CenterPlane.observed N {x : Site | x 0 ≤ p}

/-- The prediction of a coarse coordinate by the spins on and behind the mirror `p`. -/
def predict (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) {S : Finset Site}
    {I : Type} (vec : I → ↥S → ℝ) (p : ℤ) (a : I) : SpinConfiguration N → ℝ :=
  MeasureTheory.condExp (past N p) ν.toMeasure (coarse i j ν R vec a)

/-- Screening at the end of a short segment, positive/prune.md (6). The segment ends before the
mirror `p` is passed, all coarse coordinates lie on or in front of it. There is a test which
reads only the spins on and behind the mirror and the reports up to the end of the segment, it
fails with a small probability, and outside a small set of records the overlap of two
independent screened predictions has moments of the order `k ^ 0.53` at every time of the
segment. -/
def Screen (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (A γ : ℝ), 1 ≤ A → 0 < γ → ∃ ε > 0, ∃ η₁ > 0, ∃ δ > (0:ℝ), ∃ D : ℝ, ∀ η : ℝ, 0 < η → η ≤ η₁ →
    ∀ C₀ c C : ℝ, 0 < c → ∃ k₀ : ℕ, Late i j ν η C₀ fun R => ∀ k ≥ k₀, ∀ (s w τ : ℝ), 0 < s → s ≤ 1 →
      0 < w → w ≤ 1 → 0 < τ → τ ≤ 1 →
        ∀ (K m : ℕ) (P : Report.Protocol ↥(slab s w R) K) (step : ↥(slab s w R) × Fin m ≃ Fin K),
          Report.Faces P (signal i j _) ν.toMeasure step R (unit i j ν R) τ γ c C →
            ∀ (I : Type) [Fintype I] (B : ℕ) (vec : I → ↥(slab s w R) → ℝ) (layer : I → Fin B)
              (width side : Fin B → ℝ), (B:ℝ) ≤ A * Real.log k →
                Coarse (slab s w R) R k A ε B I vec layer width side →
                  ∀ (p : ℤ) (k₁ k₂ : Fin K), k₁ ≤ k₂ →
                    (k:ℝ)^D ≤ m → Report.time step k₂ - Report.time step k₁ ≤ (k:ℝ)^(-D) * R →
                      (∀ l ≤ k₂, (P.site l).val 0 ≤ p) → (∀ a x, vec a x ≠ 0 → p ≤ x.val 0) →
      let q := signal i j (slab s w R)
      let m := predict i j ν R vec p
      let u := fun (l : ℕ) (a : I) (ξ : Report.Record K) =>
        P.cond q ν.toMeasure l (fun _ => coarse i j ν R vec a) ξ
      ∃ ζ : Report.Record K → SpinConfiguration N → ℝ,
        (∀ ξ, Measurable[past N p] (ζ ξ)) ∧ (∀ ξ σ, ζ ξ σ = 0 ∨ ζ ξ σ = 1) ∧
          (∀ σ, Report.Known (k₂.val + 1) fun ξ => ζ ξ σ) ∧
            (P.total q ν.toMeasure fun ξ σ => 1 - ζ ξ σ) ≤ Real.exp (-(k:ℝ)^δ) ∧
              ∃ bad : Report.Record K → ℝ, (∀ ξ, bad ξ = 0 ∨ bad ξ = 1) ∧
                P.mean q ν.toMeasure bad ≤ Real.exp (-(k:ℝ)^δ) ∧
                  ∀ ξ, bad ξ = 0 → ∀ l : ℕ, k₁.val ≤ l → l ≤ k₂.val + 1 → ∀ r : ℕ, 1 ≤ r → r ≤ 4*k →
                    P.pair q ν.toMeasure l (fun ξ₁ σ₁ ξ₂ σ₂ => ζ ξ₁ σ₁ * ζ ξ₂ σ₂ *
                      |∑ a, (m a σ₁ - u l a ξ) * (m a σ₂ - u l a ξ)| ^ (2*r)) ξ ≤
                        (k:ℝ)^((0.53:ℝ) * (2*r))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
