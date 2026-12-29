module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Tower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Reading
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Apply the parent's interior Gibbs update to each signed mass.
The resulting signed row is supported on the parent wall. Its
absolute mass is the sum of the projected costs of its entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private

open MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Stress.Fixed Stress.Fixed.Construction
local notation "Ω" => SpinConfiguration 2

def wall {A : Type} (l : ℕ) (V : Ω → A → ℝ) (σ : Ω) (a : A) : ℝ :=
  gibbsAverage (box (l-1)) (fun τ => V τ a) σ

theorem wall_continuous {A : Type} {l : ℕ} {V : Ω → A → ℝ}
    (hv : ∀ a, Continuous (fun σ => V σ a)) (a : A) :
    Continuous (fun σ => wall l V σ a) :=
  Recovery.Layer.Match.continuous_wall betaChi _ (hv a)

theorem wall_boundary {A : Type} {l : ℕ} {V : Ω → A → ℝ}
    (hl : 1 ≤ l) (hv : ∀ a, Continuous (fun σ => V σ a))
    (hs : ∀ a, DependsOn (fun σ => V σ a) (box l : Set Site)) (a : A) :
    DependsOn (fun σ => wall l V σ a) (cubeWall l : Set Site) :=
  wall_dependsOn hl (hv a).measurable (hs a)

theorem wall_support {A : Type} {l : ℕ} {V : Ω → A → ℝ}
    (hl : 1 ≤ l) (hv : ∀ a, Continuous (fun σ => V σ a))
    (hs : ∀ a, DependsOn (fun σ => V σ a) (box l : Set Site)) (a : A) :
    DependsOn (fun σ => wall l V σ a) (box l : Set Site) :=
  (wall_boundary hl hv hs a).mono (Finset.coe_subset.mpr Finset.sdiff_subset)

theorem wall_zero {A : Type} [Fintype A] {l : ℕ} {V : Ω → A → ℝ}
    (hv : ∀ a, Continuous (fun σ => V σ a)) (hz : ∀ σ, ∑ a, V σ a = 0) (σ : Ω) :
    ∑ a, wall l V σ a = 0 := by
  simp only [wall,gibbsAverage]
  rw [← integral_finsetSum _ fun a _ =>
    (hv a).integrable_of_hasCompactSupport (.of_compactSpace _)]
  simp only [hz,integral_zero]

theorem wall_mean {A : Type} [Fintype A] {l : ℕ} {V : Ω → A → ℝ}
    (hv : ∀ a, Continuous (fun σ => V σ a)) :
    (∫ σ, ∑ a, |wall l V σ a| ∂(freeCube (reference l)).toMeasure) =
      ∑ a, projected l (fun σ => V σ a) := by
  rw [integral_finsetSum _ fun a _ =>
    (wall_continuous hv a).abs.integrable_of_hasCompactSupport (.of_compactSpace _)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private
end
