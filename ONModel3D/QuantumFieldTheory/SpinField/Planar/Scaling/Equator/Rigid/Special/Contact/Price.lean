module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Fraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Channel

/-! The trajectory is a single local, centered tensor. Its nine scalar
entries share the support radius and the bound at any fixed fraction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole

open Critical NonGaussian Filter MeasureTheory Stress.Fixed Stress.Fixed.Construction
open Selection.Observation.Estimate
open Discrete.Change.Coarse (trajectory)
open Discrete.Common (TensorWindow)
open Peak.Wall (initial trajectory_local_ratio)

variable {ν : Mesh.Grid.Law} {k : ℕ} {α κ A ξ : ℝ}

theorem tensor_fraction (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (D : ℝ) (hp : Mesh.Parameters α κ) (hA : 0 ≤ A)
    (ht : TensorWindow (trajectory ν k hk D α κ A) ξ) (hξ : 0 < ξ) :
    ∃ E : ℝ, 0 < E ∧ ∀ ρ > (0:ℝ), ∀ᶠ t in atTop,
      let V := trajectory ν k hk D α κ A t
      let r := initial ρ t
      (∀ i j, IsScalarProbe (fun σ => V σ i j)) ∧
      (∀ i j, DependsOn (fun σ => V σ i j) (box r : Set Site)) ∧
      (∀ i j, (∫ σ, V σ i j ∂ν.toMeasure) = 0) ∧
      (∀ i j, prediction (fun σ => V σ i j) r ≤ E/(r:ℝ)^3) := by
  obtain ⟨E,hE,h⟩ := prediction_fraction ht hξ
  refine ⟨E,hE,fun ρ hρ => ?_⟩
  filter_upwards [trajectory_local_ratio hν hk D hp hA hρ,h ρ hρ] with t hl hb
  obtain ⟨m,_,hu,hm,hv⟩ := hl
  intro V r
  have hd (i j) : DependsOn (fun σ => V σ i j) (box r : Set Site) :=
    ((Discrete.local_entry hu i j).enlarge ((Nat.le_succ m).trans hm)).dependsOn
  refine ⟨fun i j => ⟨hv i j,⟨r,hd i j⟩,?_⟩,hd,Ward.entry_zero hν hu,hb⟩
  intro O σ τ he
  exact congrArg (fun T : Stress.Tensor => T i j) (hu.invariant O σ τ he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole
end
