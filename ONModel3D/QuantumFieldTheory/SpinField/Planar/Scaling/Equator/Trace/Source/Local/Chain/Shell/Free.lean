module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Rigid.More.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Result

/-! The rectangular free-state estimates give both the wall
prediction and the moving-shell input to the same family of
Gaussian tests. Only the signed circuit estimate is still needed
to pass from this family to a speed bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External

namespace Shell

open Critical NonGaussian Filter MeasureTheory
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Mesh.Root (Nets)
open Selection Selection.Observation.Estimate
open Selection.Observation.Estimate.Discrete.Change.Coarse (trajectory Circuit)
open Selection.Observation.Estimate.Discrete.Change.Rigid

variable {ν : Grid.Law}

theorem prices (hν : IsFreeBoundaryState betaChi ν) :
    ∃ (α γ D a : ℝ) (P : ℕ → ℝ), 0 < α ∧ α < 1 ∧ 0 < γ ∧ γ ≤ 1 ∧
      0 < D ∧ 0 < a ∧ (∀ m, 1 ≤ P m) ∧
      (∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N) ∧ Nets.Planes ν α ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k:ℝ),
        (∀ m, More.Uniform m ν (Grid.Window.standard k hk) k D a (P m)) ∧
        ∀ A κ ξ : ℝ, 0 < A → 1 < A*γ → Parameters α κ → κ*A*3 < 1 →
          0 < ξ → ξ < 1/200 * (α/20) * κ →
          let V := trajectory ν k hk D α κ A
          Discrete.Common.TensorWindow V ξ ∧
          (∃ T : Equator.Peak.Wall.Template (Discrete.signal V), T.A = 3 ∧
            ∀ t, ∃ i, T.X t = Discrete.vector (Speed.spacing t) (V t) i) ∧
          ∃ K : ℝ, (∀ᶠ t₀ : ℝ in atTop, (∀ t ≥ t₀, Discrete.signal V t ≤ K) ∧
            (∀ t ≥ t₀, ∀ i j, IsBoundedObservable (fun σ => V t σ i j)) ∧
            Ward.ChangeBound V t₀ α κ ξ) ∧
          ∀ {S : LatticeFamily} {p : RealTest}, IsRawField S → p ≠ 0 →
            Circuit ν p k hk D α κ A ξ →
            ∃ η > (0:ℝ), ∀ᶠ t₀ in atTop, ∀ ρ : ℝ, 0 ≤ ρ → ρ < η →
              ∀ β : ℝ, β < ξ → ∀ i : Separate.Test,
                Speed.Bound (Speed.exponential (Discrete.signal V) t₀ ρ) β
                  (measurement ν S p i ∘ Speed.spacing) :=
  More.prices hν (Equator.Window.Ramp.Shell.nine_free hν)
    (Equator.Window.Ramp.Shell.average_free hν)

end Shell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External
end
