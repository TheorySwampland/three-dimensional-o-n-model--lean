module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Definition.Scaling

/-!
# Normalization of the free XY field

The unscaled field S includes the cell volume. A unit acts on the entire
vector field. Cluster laws use arbitrary vanishing sequences of positive
real spacings. The comparison of units starts from weak convergence alone.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.WightmanAxiom
open scoped Topology

/-- The two components of the spin are sampled on the same lattice. -/
abbrev LatticeFamily : Type := Spacing → SpinConfiguration 2 → Field 2

/-- The raw Riemann sum uses just the cell volume a³. -/
def IsRawField (S : LatticeFamily) : Prop :=
  IsLatticeField (fun _ => ⟨1, zero_lt_one⟩) S

variable (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)

/-- Multiply the raw field by a positive deterministic function of the spacing. -/
def law (z : Spacing → Spacing) (a : Spacing) : FieldLaw 2 :=
  ν.map fun σ => (z a).val • S a σ

/-- The L² norm of the first spin component smeared against the fixed real test p. -/
def probeNorm (p : RealTest) (a : Spacing) : ℝ :=
  Real.sqrt (∫ σ, (S a σ (componentTest 0 p)) ^ 2 ∂ν.toMeasure)

/-- Use the inverse probe norm on every mesh where it is positive.
The extension by one only matters away from the fine-mesh limit. -/
def probeUnit (p : RealTest) (a : Spacing) : Spacing :=
  if h : 0 < probeNorm ν S p a then ⟨(probeNorm ν S p a)⁻¹, inv_pos.mpr h⟩
  else ⟨1, zero_lt_one⟩

/-- All subsequential weak limits in the same probe unit. -/
def clusterLaws (p : RealTest) : Set (FieldLaw 2) :=
  {μ | ∃ a : ℕ → Spacing, Vanishing a ∧
    Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 μ)}

/-- One choice of units gives a nonzero weak limit along all positive spacings. -/
def HasFullLimit : Prop :=
  ∃ (z : Spacing → Spacing) (μ : FieldLaw 2),
    Tendsto (law ν S z) atBot (𝓝 μ) ∧ μ.toMeasure ≠ Measure.dirac (0 : Field 2)

/-- A nonzero limit in an arbitrary unit along an arbitrary vanishing sequence. -/
def IsCompetingLimit (η : FieldLaw 2) : Prop :=
  η.toMeasure ≠ Measure.dirac (0 : Field 2) ∧
    ∃ (w : Spacing → Spacing) (a : ℕ → Spacing), Vanishing a ∧
      Tendsto (fun j => law ν S w (a j)) atTop (𝓝 η)

/-- The scalar is common to all tests and both spin components. -/
def IsPositiveMultiple (η μ : FieldLaw 2) : Prop :=
  ∃ c : Spacing, η = μ.map (fun ω => c.val • ω)

/-- Compare the original sequence in the competing unit with the probe limit.
The whole sequence has convergence of all mixed moments. -/
def ClassifiesUnits (p : RealTest) (μ : FieldLaw 2) (W : JointDistribution 2 (Fin 2)) : Prop :=
  ∀ (w : Spacing → Spacing) (a : ℕ → Spacing) (η : FieldLaw 2), Vanishing a →
    Tendsto (fun j => law ν S w (a j)) atTop (𝓝 η) →
    η.toMeasure ≠ Measure.dirac (0 : Field 2) →
    ∃ c : Spacing,
      Tendsto (fun j => (w (a j)).val * probeNorm ν S p (a j)) atTop (𝓝 c.val) ∧
      (∀ b : Spacing, η = μ.map (fun ω => b.val • ω) ↔ b = c) ∧
      HasFieldLimit atTop (fun j => law ν S w (a j)) η ∧
      (∃ T V, Reconstructs η T V) ∧
      ∀ T V, Reconstructs η T V →
        ∀ n l f, V n l f = (c.val : ℂ) ^ n * W n l f

/-- For each fixed direction and quartet, the strict deficit survives
the full limit. The tests can overlap or coincide. -/
def FullDeficit (p : RealTest) (μ : FieldLaw 2) : Prop :=
  ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ f : Fin 4 → RealTest, IsQuartet f →
    (∀ᶠ a in atBot, 0 < normProduct (law ν S (probeUnit ν S p) a) e f) ∧
    fourthCumulant μ e f < 0 ∧ 0 < deficit μ e f ∧
    Tendsto (fun a => deficit (law ν S (probeUnit ν S p) a) e f) atBot (𝓝 (deficit μ e f))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling
end
