module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.WindowCovariance
public import NonzeroQFT.HankelBump

/-! Common estimates for the full-mesh law before and after multiplying
the field by a fixed constant. The dot-product kernel uses both coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint IsUnitBumpAt)
open scoped Topology

abbrev State := ProbabilityMeasure (SpinConfiguration 2)
abbrev UnitFn := Spacing → Spacing

def rounded (a : Spacing) (x : Point 2) : Point 2 := latticePoint a.val (cell a x)

def grid (ν : State) (z : UnitFn) (a : Spacing) (x y : Point 2) : ℝ :=
  (z a).val ^ 2 * twoPoint ν (cell a x - cell a y)

/-- The complex covariance is twice a single real component covariance. -/
def pair (μ : FieldLaw 2) (f g : RealTest) : ℝ := 2 * windowPair μ 0 f g

/-- The deterministic unit has a power ratio and a uniform comparison
with the box unit. No rate of convergence is required. -/
structure Regular (ν : State) (z : UnitFn) (Δ : ℝ) : Prop where
  free : IsFreeBoundaryState betaChi ν
  lower : 1 / 2 < Δ
  upper : Δ ≤ 3 / 4
  continuous : ∀ᶠ a in (atBot : Filter Spacing), ContinuousAt (fun b => (z b).val) a
  ratio : ∀ r : Spacing,
    Tendsto (fun a => (z (Dilation.mesh r a)).val / (z a).val) atBot (𝓝 (r.val ^ (-Δ)))
  bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in (atBot : Filter Spacing),
    (z a).val ^ 2 * (boxSum ν (meshRadius a) / (meshRadius a : ℝ) ^ 3) ≤ C

structure Input (ν : State) (S : LatticeFamily) (z : UnitFn) (μ : FieldLaw 2) (Δ : ℝ)
    : Prop extends Regular ν z Δ where
  raw : IsRawField S
  limit : HasFieldLimit atBot (law ν S z) μ
  nondegenerate : IsNondegenerate μ
  marginal : HasNonGaussianMarginal μ
  scales : Scales μ Δ
  reconstructs : ∃ (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2)), Reconstructs μ M W
  strict : ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ f : Fin 4 → RealTest, IsQuartet f →
    fourthCumulant μ e f < 0

/-- A continuous reading away from a collision, with arbitrary moving samples. -/
def GridLimit (ν : State) (z : UnitFn) (K : Point 2 → Point 2 → ℝ) : Prop :=
  ∀ (x y : Point 2), x ≠ y → ∀ (a : ℕ → Spacing), Vanishing a →
    ∀ (u v : ℕ → Site), Tendsto (fun j => latticePoint (a j).val (u j)) atTop (𝓝 x) →
      Tendsto (fun j => latticePoint (a j).val (v j)) atTop (𝓝 y) →
      Tendsto (fun j => (z (a j)).val ^ 2 * twoPoint ν (u j - v j)) atTop (𝓝 (K x y))

def PairLimit (μ : FieldLaw 2) (K : Point 2 → Point 2 → ℝ) : Prop :=
  ∀ (x y : Point 2), x ≠ y → ∀ (f g : ℕ → RealTest) (r : ℕ → ℝ),
    Tendsto r atTop (𝓝 0) → (∀ j, IsUnitBumpAt (f j) x (r j)) →
    (∀ j, IsUnitBumpAt (g j) y (r j)) →
    Tendsto (fun j => pair μ (f j) (g j)) atTop (𝓝 (K x y))

/-- A diagonal majorant for all sufficiently fine meshes. -/
def Dominated (ν : State) (z : UnitFn) (p : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in (atBot : Filter Spacing), ∀ x y : Point 2, x ≠ y →
    |grid ν z a x y| ≤ C * (1 + ‖x - y‖ ^ (-p))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
end
