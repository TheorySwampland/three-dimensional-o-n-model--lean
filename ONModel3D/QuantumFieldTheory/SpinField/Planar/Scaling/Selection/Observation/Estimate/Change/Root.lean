module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Root

/-! # One pair of nested report meshes at arbitrary admissible width -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh (Local)
open Displacement
open QFTInfra.LatticeMaximalCorrelation renaming shift → move
open Stress.Fixed.Construction.Mesh

/-- A single instance of the two local root estimates. The mesh
function between the endpoints is immaterial. -/
def PairRoot (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Network)
    (g : ℕ → ℝ) (A C γ c H q : ℝ) (n m : ℕ) : Prop :=
  ∀ p : Part,
    let r := 2 * reportRadius g C A m
    let M := depth A (g m)
    let Z := probe U g A p m - probe U g A p n
    ∃ (E : Observable) (W : Site → Observable),
      Rerooted ν r Z E W (H * (length g m)⁻¹ ^ 3 * Real.exp (-(c * M ^ γ))) ∧
      RootMoments ν r W (H * (length g m)⁻¹ ^ 3 * M ^ q)

/-- The two endpoint fractions may both be larger than the final
report fraction. The upper threshold is independent of the wall. -/
def VaryRoot (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Network)
    (α κ A C γ c H q : ℝ) : Prop :=
  ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ m : ℕ in atTop, ∀ (n : ℕ) (g : ℕ → ℝ), Adjacent g n m →
    reportScale α κ m ≤ g m → g m ≤ τ → PairRoot ν U g A C γ c H q n m

theorem VaryRoot.fixed {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Network}
    {α κ A C γ c H q : ℝ} (h : VaryRoot ν U α κ A C γ c H q)
    (hp : Parameters α κ) :
    RootBound ν U (reportScale α κ) A C γ c H q := by
  obtain ⟨τ,hτ,hg⟩ := h
  have hh := (reportScale_bound hp.alpha hp.kappa).tendsto_zero.eventually_le_const hτ
  filter_upwards [hp.adjacent, eventually_forall_ge_atTop.mpr (hg.and hh)] with n hn he m hi hj
  exact (he m hi).1 n _ (hn m hi hj) le_rfl (he m hi).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
