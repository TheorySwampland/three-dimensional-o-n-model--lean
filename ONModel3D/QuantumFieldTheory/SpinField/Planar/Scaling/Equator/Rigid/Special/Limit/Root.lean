module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Rigid.More.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Point

/-! The unaveraged radial estimate and its variable-width comparison
use the same table, aperture and scale parameters. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian Filter MeasureTheory
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets
open Selection Selection.Observation.Estimate
open Selection.Observation.Estimate.Discrete.Change
open Selection.Observation.Estimate.Discrete.Change.Rigid
open Displacement (NineStep)

variable {ν : Grid.Law}

theorem nine (hν : IsFreeBoundaryState betaChi ν) : NineStep hν :=
  Equator.Window.Ramp.Shell.nine_free hν

theorem roots (hν : IsFreeBoundaryState betaChi ν) :
    ∃ (α γ D a : ℝ) (P : ℕ → ℝ) (c : ℝ), 0 < α ∧ α < 1 ∧ 0 < γ ∧ γ ≤ 1 ∧
      0 < D ∧ 0 < a ∧ (∀ m, 1 ≤ P m) ∧ 0 < c ∧
      (∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N) ∧ Planes ν α ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k:ℝ),
        (∀ m, More.Uniform m ν (Grid.Window.standard k hk) k D a (P m)) ∧
        ∃ H : ℝ, 0 < H ∧ ∀ A κ : ℝ, 0 < A → Parameters α κ → κ * A * 3 < 1 → 1 < A*γ →
          VaryRoot ν (Grid.gaussian ν k hk D) α κ A 2040 γ c H 37 ∧
          Discrete.Change.Uniform ν (Grid.gaussian ν k hk D) A 2040 γ c H 37 := by
  obtain ⟨α,γ,D,a,P,c,hα,hα',hγ,hγ',hD,ha,hP,hc,hb,hp,h⟩ :=
    More.family hν (Equator.Window.Ramp.Shell.average_free hν)
  refine ⟨α,γ,D,a,P,c,hα,hα',hγ,hγ',hD,ha,hP,hc,hb,hp,?_⟩
  filter_upwards [h] with k he hk
  obtain ⟨hu,H,hH,hr⟩ := he hk
  refine ⟨hu,H,hH,?_⟩
  intro A κ hA hκ hs hg
  exact ⟨hr A κ hA hκ hs, Discrete.Change.uniform_of_nine hν (nine hν)
    (Grid.Window.standard k hk) (Grid.heights k D) hk hA.le (by norm_num) hg hc hH 37⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
