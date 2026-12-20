module

public import ONModel3D.Definition.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Definition

/-! One critical lattice state and one positive field unit for all components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open Filter MeasureTheory
open scoped InnerProductSpace Topology

variable {N : ℕ+}

/-- Positive lattice spacings and positive scalar normalization factors. -/
abbrev Spacing : Type := ↥(Set.Ioi (0 : ℝ))

/-- The meshes can be prescribed before extracting a subsequence. -/
def Vanishing (a : ℕ → Spacing) : Prop :=
  Tendsto (fun j => (a j).val) atTop (𝓝 0)

/-- Rotate every spin by the same orthogonal transformation. -/
def rotate (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (σ : SpinConfiguration N) :
    SpinConfiguration N :=
  fun x => ⟨U (σ x).val, by rw [Metric.mem_sphere, dist_zero_right, U.norm_map]; simp⟩

/-- The state at the onset of bulk order is constructed in the conclusion.
Purity compares it with all Gibbs laws, even those without translation symmetry. -/
structure IsCriticalSpinState (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop where
  positive : 0 < criticalBeta N
  stationary : IsTranslationInvariant ν
  gibbs : IsGibbsState (criticalBeta N) ν
  pure : IsPureGibbsState (criticalBeta N) ν
  orthogonal : ∀ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N,
    MeasurePreserving (rotate U) ν.toMeasure ν.toMeasure

/-- The lattice field at spacing a acts on the whole vector test. Its
normalization depends only on the spacing, before any subsequence is chosen. -/
def IsLatticeField (z : Spacing → Spacing) (F : Spacing → SpinConfiguration N → Field N) :
    Prop :=
  ∀ a, Measurable (F a) ∧ ∀ (σ : SpinConfiguration N) (f : SpinTest N),
    HasSum (fun x : Site => (a.val ^ 3 * (z a).val) *
      ⟪f (fun i => a.val * (x i : ℝ)), (σ x).val⟫_ℝ) (F a σ f)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
