module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Base.Tensor
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Base.Norm
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Source

/-! The bounds for the joint cumulants of the amplitudes without a report, module 五 of
research/phase-diagram/work/deficit.md. The exponents do not depend on the record exponent
`η` and on the record constant `C₀`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open MeasureTheory

variable {N : ℕ+}

/-- The mean of a state. -/
def state {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ℝ) : ℝ := ∫ ω, F ω ∂μ

/-- The mean of a state with a density, normalized. -/
def tilted {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (g F : Ω → ℝ) : ℝ :=
  (∫ ω, g ω * F ω ∂μ) / ∫ ω, g ω ∂μ

/-- The amplitudes in units of the root of `Y`. -/
def scaled (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (S : Finset Site)
    (x : ↥S) (σ : SpinConfiguration N) : ℝ :=
  amp i j x.val σ / Real.sqrt (unit i j ν R)

/-- The joint cumulants of the scaled amplitudes without a report. -/
def zero (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (S : Finset Site)
    {r : ℕ} (x : Fin r → ↥S) : ℝ :=
  Tensor.joint (state ν.toMeasure) (scaled i j ν R S) x

/-- The sites with the first coordinate in an interval of the length `u * R`. -/
def band (S : Finset Site) (t : ℤ) (u : ℝ) (R : ℕ) : Set ↥S :=
  {x | t < x.val 0 ∧ (x.val 0 : ℝ) ≤ t + u * R}

/-- One slot of a table against the others, as a matrix. -/
def unfold {V : Type} {r : ℕ} (a : Fin r) (T : (Fin r → V) → ℝ) :
    Matrix V ({i // i ≠ a} → V) ℝ := Matrix.of (Tensor.slot a T)

/-- The matrix of the second moments of a table of readings. -/
def gram {Ω X : Type} (E : (Ω → ℝ) → ℝ) (W : X → Ω → ℝ) : Matrix X X ℝ :=
  Matrix.of fun x y => E fun ω => W x ω * W y ω

/-- A property of the radius at the late records with given exponent and constant. -/
def Late (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (η C₀ : ℝ)
    (A : ℕ → Prop) : Prop := ∃ R₀ : ℕ, ∀ R ≥ R₀, IsRecord (double i j ν) (1+η) C₀ R → A R

/-- Square sums of the cumulants from the fourth order on, in a thin layer and with one slot
in an interval, positive/bulk.md (1). -/
def CumulantSquare (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ c > (0:ℝ), ∃ B : ℝ, ∃ η₁ > 0, ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ : ℝ, ∃ C ≥ (1:ℝ), Late i j ν η C₀ fun R =>
    ∀ w : ℝ, 1/R ≤ w → w ≤ 1 → ∀ (t : ℤ) (u : ℝ), 1/R ≤ u → u ≤ 1 → ∀ r ≥ 4, ∀ a : Fin r,
      Tensor.square (Tensor.restrict a (band (slab 1 w R) t u R) (zero i j ν R (slab 1 w R))) ≤
        (C*r)^(B*r) * w^(c*r) * u^c

/-- The second and the third cumulant in a thin layer, positive/bulk.md (4), (5). The operator
norm of the third gains more than the thickness. -/
def CumulantLow (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ c > 0, ∃ η₁ > 0, ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ : ℝ, ∃ C ≥ (1:ℝ), Late i j ν η C₀ fun R =>
    ∀ w : ℝ, 1/R ≤ w → w ≤ 1 → ∀ r : ℕ, r = 2 ∨ r = 3 → ∀ a b : Fin r,
      Schatten.top (unfold a fun x => |zero i j ν R (slab 1 w R) x|) ≤ C * w^(((r:ℝ)-1)/2+c) ∧
        ∀ (t : ℤ) (u : ℝ), 1/R ≤ u → u ≤ 1 → Schatten.norm 4 (unfold a (Tensor.restrict b
          (band (slab 1 w R) t u R) fun x => |zero i j ν R (slab 1 w R) x|)) ≤ C * (w^c * u^c)

/-- The second and the third cumulant in the full box have a Schatten norm below the fourth,
slow/cap.md. -/
def CumulantBox (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ η₁ > 0, ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ : ℝ, ∃ C : ℝ, Late i j ν η C₀ fun R =>
    ∀ r : ℕ, r = 2 ∨ r = 3 → ∀ a : Fin r,
      Schatten.norm (13/4) (unfold a fun x => |zero i j ν R (slab 1 1 R) x|) ≤ C

open scoped Classical in
/-- Square sums when `t` exceptional slots may leave the thin layer, slow/fold.md (5). -/
def CumulantExcept (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ c > 0, ∃ B : ℝ, ∃ η₁ > 0, ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ : ℝ, ∃ C ≥ (1:ℝ), Late i j ν η C₀ fun R =>
    ∀ w : ℝ, 1/R ≤ w → w ≤ 1 → ∀ r ≥ 4, ∀ T : Finset (Fin r),
      Tensor.square (fun x : Fin r → ↥(slab 1 1 R) =>
        if ∀ k ∉ T, ((x k).val 0 : ℝ) ≤ w * R then zero i j ν R (slab 1 1 R) x else 0) ≤
          (C*r)^(B*r) * w^(c*r - B*T.card)

open scoped Classical in
/-- The tables before the first report, for a kept density of nearly full mass. The low
cumulants stay close to those without a density, and the tables corrected to the third order
have small second moments, slow/start.md. -/
def CumulantStart (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ c > (0:ℝ), ∃ η₁ > 0, ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ κ₀ > 0, ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ β > (0:ℝ),
    ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, Late i j ν η C₀ fun R =>
      ∀ g : SpinConfiguration N → ℝ, Measurable g → (∀ σ, 0 ≤ g σ ∧ g σ ≤ 1) →
        1 - ∫ σ, g σ ∂ν.toMeasure ≤ Real.exp (-((n:ℝ)^κ)^β) →
          let S := slab 1 ((n:ℝ)^(-a)) R
          let E := tilted ν.toMeasure g
          let Q := scaled i j ν R S
          ∀ (t : ℤ) (u : ℝ), 1/R ≤ u → u ≤ 1 →
            (∀ r : ℕ, 1 ≤ r → r ≤ 3 → ∀ b : Fin r, Tensor.square (Tensor.restrict b (band S t u R)
              fun x => Tensor.joint E Q x - zero i j ν R S x) ≤
                Real.exp (-((n:ℝ)^κ)^β/8) * u^c) ∧
              ∀ r : ℕ, 1 ≤ r → (r:ℝ) ≤ (n:ℝ)^κ → ∀ b : Fin r,
                Schatten.norm 4 (gram (state ν.toMeasure) fun x : {x : Fin r → ↥S // x b ∈ band S t u R} =>
                  Tensor.third E Q x.val) ^ (1/2 : ℝ) ≤ ((n:ℝ)^(-a))^(c*r) * u^c

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
