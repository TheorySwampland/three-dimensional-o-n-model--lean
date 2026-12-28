module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Spin

/-! An external magnetic polynomial and the quadratic comparison used to
discard close magnetic pairs. The distance from the center is kept
fixed throughout the comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

open QFTInfra.Lattice.MaximalCorrelation (translate)

namespace ContactGrid

/-- A finite sum of magnetic words of a single order, including signed
coefficients. Each leg already carries its magnetic normalization. -/
def polynomial (z : Spacing → Spacing) (b : Spacing) {n : ℕ} (l : Fin n → Fin 2)
    (Y : Finset (Fin n → Site)) (q : (Fin n → Site) → ℝ) : Observable :=
  fun σ => ∑ y ∈ Y, q y * spinWord z b l y σ

/-- Every magnetic position used by the polynomial lies outside the
ball of radius 2⁻ʲ around the stress center. -/
def Outside (b : Spacing) (j : ℕ) (x : Site) {n : ℕ} (Y : Finset (Fin n → Site))
    (q : (Fin n → Site) → ℝ) : Prop :=
  ∀ y ∈ Y, q y ≠ 0 → ∀ i,
    1 < ((2 : ℝ)^j)^2 * radius (position b x - position b (y i))^2

/-- A fixed-distance comparison for polynomial probes. Absolute values of
the coefficients and a common first-component direction are used on the
right, so no sign information is required of the mixed word. -/
def ExteriorComparison (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) (a : ℕ → Spacing) (W : Part → Width)
    (n : ℕ) : Prop :=
  ∀ (j : ℕ) (l : Fin n → Fin 2) (t : Fin 3 × Fin 3), ∃ C : ℝ, 0 < C ∧
    ∀ᶠ k in atTop, ∀ (x : Site) (Y : Finset (Fin n → Site)) (q : (Fin n → Site) → ℝ),
      Outside (a k) j x Y q →
      (∫ σ, readTensor Δ B z D (a k) k (Insertion.pair t) W (translate x σ) *
          polynomial z (a k) l Y q σ ∂ν.toMeasure)^2 ≤
        C * ∫ σ, (polynomial z (a k) (fun _ => 0) Y (fun y => |q y|) σ)^2 ∂ν.toMeasure

variable {n : ℕ} {Y : Finset (Fin n → Site)} {q : (Fin n → Site) → ℝ}

theorem polynomial_continuous (z : Spacing → Spacing) (b : Spacing) (l : Fin n → Fin 2)
    (Y : Finset (Fin n → Site)) (q : (Fin n → Site) → ℝ) :
    Continuous (polynomial z b l Y q) := by
  refine continuous_finsetSum _ fun y _ => continuous_const.mul ?_
  refine continuous_finsetProd _ fun i _ => continuous_const.mul ?_
  have hc : Continuous (fun σ : SpinConfiguration 2 => (σ (y i)).val) :=
    continuous_subtypeVal.comp (continuous_apply _)
  exact (EuclideanSpace.proj (l i)).continuous.comp hc

theorem polynomial_bounded (z : Spacing → Spacing) (b : Spacing) (l : Fin n → Fin 2)
    (Y : Finset (Fin n → Site)) (q : (Fin n → Site) → ℝ) :
    IsBoundedObservable (polynomial z b l Y q) :=
  .of_continuous (polynomial_continuous z b l Y q)

theorem polynomial_dependsOn (z : Spacing → Spacing) (b : Spacing) (l : Fin n → Fin 2)
    {U : Set Site} (hu : ∀ y ∈ Y, q y ≠ 0 → ∀ i, y i ∈ U) :
    DependsOn (polynomial z b l Y q) U := by
  intro σ τ h
  refine Finset.sum_congr rfl fun y hy => ?_
  by_cases hq : q y = 0
  · simp only [hq, zero_mul]
  refine congrArg (q y * ·) (Finset.prod_congr rfl fun i _ => ?_)
  rw [h _ (hu y hy hq i)]

theorem Outside.dependsOn {b : Spacing} {j : ℕ} {x : Site}
    (h : Outside b j x Y q) (z : Spacing → Spacing) (l : Fin n → Fin 2) :
    DependsOn (polynomial z b l Y q)
      {u | 1 < ((2 : ℝ)^j)^2 * radius (position b x - position b u)^2} :=
  polynomial_dependsOn z b l h

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
