module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Terminal

/-! One matrix bounds the second moments of the tables with a gap during a piece of a segment,
part (b) of the module 十 of research/phase-diagram/work/deficit.md, slow/cap.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open MeasureTheory

variable {N : ℕ+}

namespace Report

variable {V Ω : Type} [MeasurableSpace Ω] {K : ℕ}

/-- The density of a kept event while the report `k` is revealed in small steps. The position
`t` runs from zero, before the report, to one of the signs. -/
def Protocol.partway (P : Protocol V K) (q : V → Ω → ℝ) (G : Record K → Ω → ℝ) (k : Fin K)
    (t : ℝ) (ξ : Record K) (ω : Ω) : ℝ :=
  ((1+t)/2 * (1 + P.gain k ξ * q (P.site k) ω) *
      P.ahead q (k.val+1) G (Function.update ξ k true) ω +
    (1-t)/2 * (1 - P.gain k ξ * q (P.site k) ω) *
      P.ahead q (k.val+1) G (Function.update ξ k false) ω) / 2

/-- The part of a decreasing weight which is lost at the step `k`, seen after the step. -/
def Protocol.lossMean (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (g : ℕ → Record K → Ω → ℝ)
    (G : Record K → Ω → ℝ) (k : Fin K) (F : Ω → ℝ) (ξ : Record K) : ℝ :=
  P.cond q μ (k.val+1) (fun ξ' ω => (g k.val ξ' ω - g (k.val+1) ξ' ω) * F ω) ξ /
    P.cond q μ (k.val+1) G ξ

/-- A decreasing family of indicators which ends with the kept event and passes every test. -/
structure Keeping (P : Protocol V K) (q : V → Ω → ℝ) {I : Type} (ζ : I → Record K → Ω → ℝ)
    (g : ℕ → Record K → Ω → ℝ) : Prop where
  known : ∀ k ω, Known k fun ξ => g k ξ ω
  measurable : ∀ k ξ, Measurable (g k ξ)
  indicator : ∀ k ξ ω, g k ξ ω = 0 ∨ g k ξ ω = 1
  anti : ∀ k l ξ ω, k ≤ l → g l ξ ω ≤ g k ξ ω
  compare : ∀ b k ξ ω, g k ξ ω ≤ 2 * P.ahead q k (ζ b) ξ ω
  pass : ∀ b ξ ω, g K ξ ω ≤ ζ b ξ ω

end Report

/-- The tables of the group of a test, with the shape weight, the factorial and the radius `v`,
corrected with the mean `E`. -/
def groupTable (A : ℝ) (L R : ℕ) (v : ℝ) (p : ℤ) {S : Finset Site} {r : ℕ}
    (Q : ↥S → SpinConfiguration N → ℝ) (E : (SpinConfiguration N → ℝ) → ℝ)
    (e : Fin r) (I : Set ↥S) (x : {x : Fin r → ↥S // Group A R p x ∧ x e ∈ I})
    (σ : SpinConfiguration N) : ℝ :=
  Real.sqrt (shape A L R x.val) / (Real.sqrt (r.factorial) * v ^ r) * Tensor.third E Q x.val σ

open scoped Classical in
/-- The common bound on the pieces of a segment. The pieces are known at their time and there are
at most `r ^ D` of them for a test of the order `r`. On one piece the second moments of the
tables of the group are bounded by one matrix, and the lost parts of the weight add up to a
matrix of the same size. Both hold as long as the kept event has mass one half and the low
cumulants were small before. -/
def Cap (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ A₀ : ℝ, ∀ A ≥ A₀, ∃ κ₀ > (0:ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ β > (0:ℝ),
    ∀ γ > (0:ℝ), ∃ η₁ > (0:ℝ), ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ c C : ℝ, 0 < c → ∀ p : ℕ,
      ∃ D : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, Late i j ν η C₀ fun R => ∃ m₀ : ℕ, ∀ (s τ : ℝ), 0 < s → s ≤ 1 →
        0 < τ → τ ≤ 1 → ∀ (K m : ℕ) (P : Report.Protocol ↥(slab s ((n:ℝ)^(-a)) R) K)
          (step : ↥(slab s ((n:ℝ)^(-a)) R) × Fin m ≃ Fin K), m₀ ≤ m →
          Report.Faces P (signal i j _) ν.toMeasure step R (unit i j ν R) τ γ c C →
      let S := slab s ((n:ℝ)^(-a)) R
      let L := firstOrder κ n
      let J := lastOrder A R
      let q := signal i j S
      let Q := scaled i j ν R S
      let μ := ν.toMeasure
      ∀ (I : Type) [Fintype I] (𝒯 : Test i j ν R L J A P I) (g : ℕ → Report.Record K → _ → ℝ),
        Report.Keeping P q 𝒯.pass g →
        (P.total q μ fun ξ σ => 1 - g K ξ σ) ≤ Real.exp (-((n:ℝ)^κ)^β) →
        let G := g K
        let E := fun (l : Fin K) (t : ℝ) (ξ : Report.Record K) => denseMean P q μ l ξ (P.partway q G l t ξ)
        ∀ v : I → ℝ, (∀ b, (𝒯.order b : ℝ) ^ (-0.03 : ℝ) ≤ v b ∧ v b ≤ 1) →
        ∃ (piece : I → Fin K → Report.Record K → ℕ) (bad : Report.Record K → ℝ),
          (∀ b l, Report.Known l.val (piece b l)) ∧ (∀ b l l' ξ, l ≤ l' → piece b l ξ ≤ piece b l' ξ) ∧
          (∀ b l ξ, (piece b l ξ : ℝ) ≤ (𝒯.order b : ℝ) ^ D) ∧ (∀ ξ, bad ξ = 0 ∨ bad ξ = 1) ∧
          P.mean q μ bad ≤ (n:ℝ)^(-(p:ℝ)) ∧
          ∀ ξ, bad ξ = 0 → ∀ b, ∀ (e : Fin (𝒯.order b)) (t₀ : ℤ) (u : ℝ), 1/R ≤ u → u ≤ 1 → ∀ w : ℕ,
            let active := fun l : Fin K => 𝒯.start b ≤ l ∧ l ≤ 𝒯.stop b ∧ piece b l ξ = w ∧
              ∀ l', 𝒯.start b ≤ l' → l' ≤ l → 1/2 ≤ P.cond q μ l' G ξ ∧
                ∀ t : ℝ, -1 ≤ t → t ≤ 1 → LowSmall (E l' t ξ) Q (𝒯.mirror b) R (𝒯.order b) A
            let bound := (𝒯.order b : ℝ) ^ (-(0.03 * (𝒯.order b : ℝ))) * u ^ (1/1000 : ℝ)
            (∃ M, Schatten.norm (7/2) M ^ (1/2 : ℝ) ≤ bound ∧ ∀ l, active l → ∀ t : ℝ, -1 ≤ t → t ≤ 1 →
              Schatten.Below (gram (fun F => P.cond q μ l (fun ξ' σ => 𝒯.pass b ξ' σ * F σ) ξ)
                (groupTable A L R (v b) (𝒯.mirror b) Q (E l t ξ) e (band S t₀ u R))) M) ∧
            Schatten.norm (7/2) (∑ l : Fin K, if active l then
              gram (fun F => P.lossMean q μ g G l F ξ) (groupTable A L R (v b) (𝒯.mirror b) Q
                (denseMean P q μ (l.val+1) ξ (P.ahead q (l.val+1) G ξ)) e (band S t₀ u R)) else 0) ^
                  (1/2 : ℝ) ≤ bound

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
