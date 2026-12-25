module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Screen
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Base.Shape

/-! The tables at the orders between `L` and `J` whose slots keep a gap from the face which is
read, module 九 of research/phase-diagram/work/deficit.md, slow/junction.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open MeasureTheory

variable {N : ℕ+}

/-- The weight of a table: the slot of the rank `k ≥ L` from the front pays `k ^ A` times its
distance from the last slot in units of `R`, positive/ladder.md. -/
def shape (A : ℝ) (L R : ℕ) {S : Finset Site} {r : ℕ} (x : Fin r → ↥S) : ℝ :=
  Shape.weight A L R fun a => ((x a).val 0).toNat

/-- The parameters of the orders: the first order `L = n ^ κ` with a gap, the last order
`J = R ^ (1 / (A + 1))`. -/
def firstOrder (κ : ℝ) (n : ℕ) : ℕ := ⌈(n:ℝ) ^ κ⌉₊

/-- The last order. -/
def lastOrder (A : ℝ) (R : ℕ) : ℕ := ⌈(R:ℝ) ^ (1/(A+1))⌉₊

/-- The gap at an order, zero at the last order. -/
def gap (A : ℝ) (R r : ℕ) : ℝ := if r < lastOrder A R then (R:ℝ) * (r:ℝ) ^ (-(A+1)) else 0

/-- A finite family of tests, each for one order, one segment of steps and one mirror. -/
structure Test (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R L J : ℕ) (A : ℝ)
    {S : Finset Site} {K : ℕ} (P : Report.Protocol ↥S K) (I : Type) where
  order : I → ℕ
  start : I → Fin K
  stop : I → Fin K
  mirror : I → ℤ
  pass : I → Report.Record K → SpinConfiguration N → ℝ
  range : ∀ b, L ≤ order b ∧ order b ≤ J
  segment : ∀ b, start b ≤ stop b
  behind : ∀ b, ∀ l ≤ stop b, (P.site l).val 0 ≤ mirror b
  indicator : ∀ b ξ σ, pass b ξ σ = 0 ∨ pass b ξ σ = 1
  measurable : ∀ b ξ, Measurable[past N (mirror b)] (pass b ξ)
  known : ∀ b σ, Report.Known ((stop b).val + 1) fun ξ => pass b ξ σ

/-- The tables of the group of a mirror: all slots keep the gap from the mirror, and one slot is
within a multiple of the gap. -/
def Group (A : ℝ) (R : ℕ) (p : ℤ) {S : Finset Site} {r : ℕ} (x : Fin r → ↥S) : Prop :=
  (∀ a, (p:ℝ) + gap A R r / 16 ≤ (x a).val 0) ∧ (r < lastOrder A R → ∀ a, p < (x a).val 0) ∧
    ∃ a, ((x a).val 0 : ℝ) ≤ p + gap A R r / 4 + 2

/-- The density of a kept event at a time: bounded by the test, of mass at least one eighth. -/
structure Density {S : Finset Site} {K : ℕ} (P : Report.Protocol ↥S K)
    (q : ↥S → SpinConfiguration N → ℝ) (μ : Measure (SpinConfiguration N)) (l : ℕ)
    (ξ : Report.Record K) (ζ : Report.Record K → SpinConfiguration N → ℝ)
    (h : SpinConfiguration N → ℝ) : Prop where
  measurable : Measurable h
  range : ∀ σ, 0 ≤ h σ ∧ h σ ≤ 1
  mass : 1/8 ≤ P.cond q μ l (fun _ => h) ξ
  below : ∀ F : SpinConfiguration N → ℝ, Report.Tame F → (∀ σ, 0 ≤ F σ) →
    P.cond q μ l (fun _ σ => h σ * F σ) ξ ≤ 2 * P.cond q μ l (fun ξ' σ => ζ ξ' σ * F σ) ξ

/-- The mean for a density at a time. -/
def denseMean {S : Finset Site} {K : ℕ} (P : Report.Protocol ↥S K)
    (q : ↥S → SpinConfiguration N → ℝ) (μ : Measure (SpinConfiguration N)) (l : ℕ)
    (ξ : Report.Record K) (h F : SpinConfiguration N → ℝ) : ℝ :=
  P.cond q μ l (fun _ σ => h σ * F σ) ξ / P.cond q μ l (fun _ => h) ξ

/-- The second and the third cumulant are small on every short interval in front of a mirror. -/
def LowSmall {S : Finset Site} (E : (SpinConfiguration N → ℝ) → ℝ)
    (Q : ↥S → SpinConfiguration N → ℝ) (p : ℤ) (R r : ℕ) (A : ℝ) : Prop :=
  ∀ e : ℕ, e = 2 ∨ e = 3 → ∀ (t : ℤ), p ≤ t + 1 → ∀ a : Fin e,
    Schatten.norm 4 (unfold a fun x : Fin e → ↥S =>
      open scoped Classical in
      if ∀ a, x a ∈ band S t (10 * (r:ℝ) ^ (2 - A)) R then Tensor.joint E Q x else 0) ≤
        (r:ℝ) ^ (-200 : ℝ)

open scoped Classical in
/-- The tables corrected to the third order have small second moments at every order from `L`
to `J`, after a screening which fails with a small probability. The bound holds for every
density of a kept event whose low cumulants are small on short intervals. -/
def Terminal (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ A₀ : ℝ, ∀ A ≥ A₀, ∃ κ₀ > 0, ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ β > (0:ℝ),
    ∀ γ > 0, ∃ η₁ > 0, ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ c C : ℝ, 0 < c → ∀ p : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Late i j ν η C₀ fun R => ∃ m₀ : ℕ, ∀ (s τ : ℝ), 0 < s → s ≤ 1 → 0 < τ → τ ≤ 1 →
        ∀ (K m : ℕ) (P : Report.Protocol ↥(slab s ((n:ℝ)^(-a)) R) K)
          (step : ↥(slab s ((n:ℝ)^(-a)) R) × Fin m ≃ Fin K), m₀ ≤ m →
          Report.Faces P (signal i j _) ν.toMeasure step R (unit i j ν R) τ γ c C →
      let S := slab s ((n:ℝ)^(-a)) R
      let L := firstOrder κ n
      let J := lastOrder A R
      let q := signal i j S
      let Q := scaled i j ν R S
      ∃ (I : Type) (_ : Fintype I) (𝒯 : Test i j ν R L J A P I),
        (∑ b, P.total q ν.toMeasure fun ξ σ => 1 - 𝒯.pass b ξ σ) ≤ Real.exp (-((n:ℝ)^κ)^β) ∧
        (∀ r, L ≤ r → r ≤ J → ∀ (l : Fin K) (x : Fin r → ↥S),
          (∀ e, ((P.site l).val 0 : ℝ) + gap A R r / 2 ≤ (x e).val 0) →
            ∃ b, 𝒯.order b = r ∧ 𝒯.start b ≤ l ∧ l ≤ 𝒯.stop b ∧ Group A R (𝒯.mirror b) x) ∧
        ∃ bad : Report.Record K → ℝ, (∀ ξ, bad ξ = 0 ∨ bad ξ = 1) ∧
          P.mean q ν.toMeasure bad ≤ (n:ℝ)^(-(p:ℝ)) ∧
          ∀ ξ, bad ξ = 0 → ∀ b, ∀ l : ℕ, (𝒯.start b).val ≤ l → l ≤ (𝒯.stop b).val + 1 →
            ∀ h, Density P q ν.toMeasure l ξ (𝒯.pass b) h →
              LowSmall (denseMean P q ν.toMeasure l ξ h) Q (𝒯.mirror b) R (𝒯.order b) A →
                ∀ (e : Fin (𝒯.order b)) (t : ℤ) (u : ℝ), 1/R ≤ u → u ≤ 1 →
                  Schatten.norm 4 (gram (fun F => P.cond q ν.toMeasure l
                    (fun ξ' σ => 𝒯.pass b ξ' σ * F σ) ξ)
                      fun (x : {x : Fin (𝒯.order b) → ↥S // Group A R (𝒯.mirror b) x ∧
                        x e ∈ band S t u R}) σ => Real.sqrt (shape A L R x.val) *
                          Tensor.third (denseMean P q ν.toMeasure l ξ h) Q x.val σ) ^ (1/2 : ℝ) ≤
                    (𝒯.order b : ℝ) ^ (0.39 * (𝒯.order b : ℝ)) * u ^ (1/16 : ℝ)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
