module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Cap

/-! The screened tests used in the common stop, slow/junction.md and slow/cap.md. The cap
is needed for the tests of the cover only. Both the number of tests of one order and the
number of pieces of a test may grow polynomially in that order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open MeasureTheory Finset

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {S : Finset Site} {L J R K : ℕ} {A : ℝ} {P : Report.Protocol ↥S K}
  {I : Type} [Fintype I]

/-- The slots on which the rise stops belong to at least one test at this step. -/
structure Cover (𝒯 : Test i j ν R L J A P I) (d cost : ℝ) : Prop where
  count : ∀ r, L ≤ r → r ≤ J → (#{b | 𝒯.order b = r} : ℝ) ≤ (r:ℝ)^d
  loss : (∑ b, P.total (signal i j _) ν.toMeasure fun ξ σ => 1 - 𝒯.pass b ξ σ) ≤ cost
  cover : ∀ r, L ≤ r → r ≤ J → ∀ (l : Fin K) (x : Fin r → ↥S),
    (∀ e, ((P.site l).val 0 : ℝ) + gap A R r / 2 ≤ (x e).val 0) →
      ∃ b, 𝒯.order b = r ∧ 𝒯.start b ≤ l ∧ l ≤ 𝒯.stop b ∧ Group A R (𝒯.mirror b) x

open scoped Classical in
/-- The segment estimate of `Cap`, specialized to a given family of tests. -/
def Pieces (𝒯 : Test i j ν R L J A P I) (D keepLoss badLoss : ℝ) : Prop :=
  let q := signal i j S
  let Q := scaled i j ν R S
  let μ := ν.toMeasure
  ∀ g : ℕ → Report.Record K → SpinConfiguration N → ℝ,
    Report.Keeping P q 𝒯.pass g →
    (P.total q μ fun ξ σ => 1 - g K ξ σ) ≤ keepLoss →
    let G := g K
    let E := fun (l : ℕ) (ξ : Report.Record K) => denseMean P q μ l ξ (P.ahead q l G ξ)
    ∀ v : I → ℝ, (∀ b, (𝒯.order b : ℝ) ^ (-0.03 : ℝ) ≤ v b ∧ v b ≤ 1) →
    ∃ (piece : I → Fin K → Report.Record K → ℕ) (bad : Report.Record K → ℝ),
      (∀ b l, Report.Known l.val (piece b l)) ∧ (∀ b l l' ξ, l ≤ l' → piece b l ξ ≤ piece b l' ξ) ∧
      (∀ b l ξ, (piece b l ξ : ℝ) ≤ (𝒯.order b : ℝ) ^ D) ∧ (∀ ξ, bad ξ = 0 ∨ bad ξ = 1) ∧
      P.mean q μ bad ≤ badLoss ∧
      ∀ ξ, bad ξ = 0 → ∀ b, ∀ (e : Fin (𝒯.order b)) (t₀ : ℤ) (u : ℝ), 1/R ≤ u → u ≤ 1 → ∀ w : ℕ,
        let active := fun l : Fin K => 𝒯.start b ≤ l ∧ l ≤ 𝒯.stop b ∧ piece b l ξ = w ∧
          ∀ l', 𝒯.start b ≤ l' → l' ≤ l → 1/2 ≤ P.cond q μ l' G ξ ∧
            LowSmall (E l' ξ) Q (𝒯.mirror b) R (𝒯.order b) A
        let bound := (𝒯.order b : ℝ) ^ (-(0.03 * (𝒯.order b : ℝ))) * u ^ (1/1000 : ℝ)
        (∃ M, Schatten.norm (7/2) M ^ (1/2 : ℝ) ≤ bound ∧ ∀ l, active l →
          Schatten.Below (gram (fun F => P.cond q μ l (fun ξ' σ => 𝒯.pass b ξ' σ * F σ) ξ)
            (groupTable A L R (v b) (𝒯.mirror b) Q (E l ξ) e (band S t₀ u R))) M) ∧
        Schatten.norm (7/2) (∑ l : Fin K, if active l ∧ 1/2 ≤ P.cond q μ (l.val+1) G ξ ∧
            LowSmall (E (l.val+1) ξ) Q (𝒯.mirror b) R (𝒯.order b) A then
          gram (fun F => P.lossMean q μ g G l F ξ) (groupTable A L R (v b) (𝒯.mirror b) Q
            (E (l.val+1) ξ) e (band S t₀ u R)) else 0) ^
              (1/2 : ℝ) ≤ bound

/-- The simultaneous output of the terminal estimate and the cap. The loss allowed for
the kept law can have any fixed positive exponent, including one smaller than the
exponent of the loss of the tests. -/
def Screened (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ A₀ : ℝ, ∀ A ≥ A₀, ∃ κ₀ > 0, ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∃ b > (0:ℝ), ∀ β > (0:ℝ), ∀ γ > (0:ℝ), ∃ η₁ > 0, ∀ η : ℝ, 0 < η → η ≤ η₁ →
    ∀ C₀ c C : ℝ, 0 < c → ∀ p : ℕ, ∃ d D : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Late i j ν η C₀ fun R => ∃ m₀ : ℕ, ∀ (s τ : ℝ), 0 < s → s ≤ 1 → 0 < τ → τ ≤ 1 →
        ∀ (K m : ℕ) (P : Report.Protocol ↥(slab s ((n:ℝ)^(-a)) R) K)
          (step : ↥(slab s ((n:ℝ)^(-a)) R) × Fin m ≃ Fin K), m₀ ≤ m →
          Report.Faces P (signal i j _) ν.toMeasure step R (unit i j ν R) τ γ c C →
            ∃ (I : Type) (_ : Fintype I)
              (𝒯 : Test i j ν R (firstOrder κ n) (lastOrder A R) A P I),
              Cover 𝒯 d (Real.exp (-((n:ℝ)^κ)^b)) ∧
              Pieces 𝒯 D (Real.exp (-((n:ℝ)^κ)^β)) ((n:ℝ)^(-(p:ℝ)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
