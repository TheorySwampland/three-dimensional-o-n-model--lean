module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Input

/-! Static inputs to the common bound, slow/cap.md (2), (3). They concern each test
of the same cover. The lower orders use the height of the group as a fixed base. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset MeasureTheory Report

variable {S : Finset Site} {r : ℕ} {V Ω : Type}

/-- Height at the right end of the group of possible minima. -/
def base (A : ℝ) (R r : ℕ) (p : ℤ) : ℕ := ⌈(p:ℝ) + gap A R r / 4 + 2⌉₊

/-- Admissibility of each slot, with one slot marked. -/
def slots (A : ℝ) (R : ℕ) (p : ℤ) (e : Fin r) (I : Set ↥S) (a : Fin r) (x : ↥S) : Prop :=
  (p:ℝ) + gap A R r / 16 ≤ x.val 0 ∧ (r < lastOrder A R → p < x.val 0) ∧ (a = e → x ∈ I)

/-- Width factor of a subtable, one if the distinguished slot was deleted. -/
def factor (e : Fin r) (u : ℝ) (B : Finset (Fin r)) : ℝ := if e ∈ B then u else 1

open scoped Classical in
/-- The indicator of a rectangular restriction on a subtable. -/
def mask (M : Fin r → V → Prop) (B : Finset (Fin r)) (x : ↥B → V) : ℝ :=
  if ∀ i : ↥B, M i (x i) then 1 else 0

/-- Square root of the shape weight with fixed base for every subtable. -/
def height (A : ℝ) (L R r : ℕ) (p : ℤ) {B : Finset (Fin r)} (x : ↥B → ↥S) : ℝ :=
  Real.sqrt (Real.exp (-(Shape.costFrom A L R (base A R r p)
    (fun i => ((x i).val 0).toNat) / R)))

/-- The test table of an arbitrary suborder. -/
def table (A : ℝ) (L R : ℕ) (p : ℤ) (Q : ↥S → Ω → ℝ) (E : (Ω → ℝ) → ℝ)
    (M : Fin r → ↥S → Prop) (B : Finset (Fin r)) (x : ↥B → ↥S) (ω : Ω) : ℝ :=
  height A L R r p x * mask M B x * Tensor.third E Q x ω

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {L J R K : ℕ} {A : ℝ} {P : Protocol ↥S K} {I : Type}

/-- The zeroth through third moments of the zero-field Appell tables, without dividing
by the probability of the kept event. -/
def low {U : Type} [MeasurableSpace Ω] {d : ℕ} (P : Protocol U d) (q : U → Ω → ℝ)
    (μ : Measure Ω) (G : Record d → Ω → ℝ) (Q : V → Ω → ℝ)
    (M : Fin r → V → Prop) (B : Finset (Fin r)) (l : ℕ) (ξ : Record d) (x : ↥B → V) : ℝ :=
  mask M B x * P.cond q μ l (fun η ω => G η ω * Tensor.appell (state μ) Q x ω) ξ

/-- The static estimate for all suborders with the same shape base and the same density
test. This is (2), with the factor for the order enlarged uniformly to `r^(0.37*r)`. -/
def High (𝒯 : Test i j ν R L J A P I) (b : I) (l : ℕ) (ξ : Record K) : Prop :=
  let r := 𝒯.order b
  let p := 𝒯.mirror b
  let q := signal i j S
  let Q := scaled i j ν R S
  ∀ h, Density P q ν.toMeasure l ξ (𝒯.pass b) h →
    let E := denseMean P q ν.toMeasure l ξ h
    LowSmall E Q p R r A →
    ∀ (e : Fin r) (t : ℤ) (u : ℝ), 1/R ≤ u → u ≤ 1 → ∀ B : Finset (Fin r),
      Schatten.norm (7/2) (gram (fun F => P.cond q ν.toMeasure l
        (fun η σ => 𝒯.pass b η σ * F σ) ξ)
        (table A L R p Q E (slots A R p e (band S t u R)) B)) ^ (1/2 : ℝ) ≤
          (r:ℝ) ^ (0.37 * (r:ℝ)) * factor e (u ^ (1/50 : ℝ)) B

/-- In (3) only a fixed moment at the final time is needed. The maximal estimate
and the estimates at the random endpoints will follow on the report tree. -/
def Low (𝒯 : Test i j ν R L J A P I) (b : I) (G : Record K → SpinConfiguration N → ℝ)
    (d : ℝ) : Prop :=
  let r := 𝒯.order b
  let p := 𝒯.mirror b
  let q := signal i j S
  let Q := scaled i j ν R S
  ∀ (e : Fin r) (t : ℤ) (u : ℝ), 1/R ≤ u → u ≤ 1 → ∀ B : Finset (Fin r), #B ≤ 3 →
    P.norm q ν.toMeasure 2000 (fun ξ => Tensor.square
      (low P q ν.toMeasure G Q (slots A R p e (band S t u R)) B ((𝒯.stop b).val+1) ξ)) ≤
        (r:ℝ) ^ d * factor e (u ^ (1/25 : ℝ)) B

/-- The two static estimates at a given radius and on the tests of a given cover. -/
structure Static (𝒯 : Test i j ν R L J A P I) (d badLoss : ℝ) : Prop where
  high : ∃ bad : Record K → ℝ, (∀ ξ, bad ξ = 0 ∨ bad ξ = 1) ∧
    P.mean (signal i j S) ν.toMeasure bad ≤ badLoss ∧
    ∀ ξ, bad ξ = 0 → ∀ b, ∀ l : ℕ, (𝒯.start b).val ≤ l → l ≤ (𝒯.stop b).val + 1 →
      High 𝒯 b l ξ
  low : ∀ g, Keeping P (signal i j S) 𝒯.pass g → ∀ b, Low 𝒯 b (g K) d

/-- Static estimates supplied by the terminal argument for the screened family. -/
def Input (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ A₀ : ℝ, ∀ A ≥ A₀, ∃ κ₀ > 0, ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∃ b > (0:ℝ), ∀ γ > (0:ℝ), ∃ η₁ > 0, ∀ η : ℝ, 0 < η → η ≤ η₁ →
    ∀ C₀ c C : ℝ, 0 < c → ∀ p : ℕ, ∃ d d' : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Late i j ν η C₀ fun R => ∃ m₀ : ℕ, ∀ (s τ : ℝ), 0 < s → s ≤ 1 → 0 < τ → τ ≤ 1 →
        ∀ (K m : ℕ) (P : Protocol ↥(slab s ((n:ℝ)^(-a)) R) K)
          (step : ↥(slab s ((n:ℝ)^(-a)) R) × Fin m ≃ Fin K), m₀ ≤ m →
          Faces P (signal i j _) ν.toMeasure step R (unit i j ν R) τ γ c C →
            ∃ (I : Type) (_ : Fintype I)
              (𝒯 : Test i j ν R (firstOrder κ n) (lastOrder A R) A P I),
              Joint.Cover 𝒯 d (Real.exp (-((n:ℝ)^κ)^b)) ∧
              Static 𝒯 d' ((n:ℝ)^(-(p:ℝ)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
