module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Fiber

/-! A finite window of the magnetic heat operator detects the exact
cubic multiplicity on an open dense set of laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank

open Filter Module Submodule Set Selection.Threshold
open scoped InnerProductSpace Topology

variable {X : Type*} [TopologicalSpace X] {F : X → Fiber}

/-- Continuity is asked only of two Gram kernels. The labels may
be redundant and have no topology. No nonmagnetic vector is moved. -/
structure Window (F : X → Fiber) (I : Type*) where
  w : ∀ x, I → (F x).E
  T : ∀ x, (F x).E →ₗ[ℝ] (F x).E
  finite : ∀ x, FiniteDimensional ℝ (span ℝ (range (w x)))
  gram : ∀ i j, Continuous (fun x => ⟪w x i,w x j⟫_ℝ)
  shifted : ∀ i j, Continuous (fun x => ⟪T x (w x i),T x (w x j)⟫_ℝ)
  cubic : ∀ x, span ℝ (range (w x)) ⊓ LinearMap.ker (T x) = (F x).cubic

def Regular (F : X → Fiber) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, (F y).multiplicity = (F x).multiplicity

theorem Regular.nearby {x : X} (h : Regular F x) :
    ∀ᶠ y in 𝓝 x, Regular F y := by
  unfold Regular at *
  filter_upwards [h, h.eventually_nhds] with y hy hz
  exact hz.mono fun z he => he.trans hy.symm

theorem isOpen_regular (F : X → Fiber) : IsOpen {x | Regular F x} :=
  isOpen_iff_mem_nhds.mpr fun _ h => Regular.nearby h

theorem Window.regular [BaireSpace X] {I : Type*} (w : Window F I) :
    Dense {x | Regular F x} := by
  have h := kernel w.w w.T w.finite w.gram w.shifted
  have he (x : X) : finrank ℝ ↥(span ℝ (range (w.w x)) ⊓ LinearMap.ker (w.T x)) =
      (F x).multiplicity :=
    congrArg (fun S : Submodule ℝ (F x).E => finrank ℝ S) (w.cubic x)
  exact h.mono fun x hx => Filter.Eventually.mono hx fun y hy =>
    (he y).symm.trans (hy.trans (he x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank
