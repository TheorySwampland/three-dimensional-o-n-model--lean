module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Size

/-! A local hypothesis on bounded pairs, in one optical chart at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set Critical NonGaussian
open QFTInfra.Foundation (Point radius)
open Stress.Fixed (Observable)
open Cloud (compactPair)
open scoped Topology
open scoped Classical

namespace Regular

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}

def value {t : ℕ → ℝ} {X : ℕ → Observable} (A : Mixed.Table u ν t X)
    (φ : ℝ → ℝ) (d : ℝ) (p z : Point 2) (T : ℝ) :=
  compactPair A φ (T • density d 1 p) (fun x => logSize 1 p x - log T/d) 0 z

def Local {t : ℕ → ℝ} {X : ℕ → Observable} (A : Mixed.Table u ν t X)
    (φ : ℝ → ℝ) (d U : ℝ) : Prop :=
  ∀ T > (0:ℝ), ∃ C η : ℝ, 0 < η ∧
    ∀ p z : Point 2, radius p ≤ 2 → radius z ≤ 2 → z ≠ 0 →
    |value A φ d p z T - vacuum U z| ≤ C * ‖z‖^(-5+η) ∧
    ∀ t ∈ Icc (T/2) (2*T), |deriv (value A φ d p z) t| ≤ C * ‖z‖^(-5+η)

end Regular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
