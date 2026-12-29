module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Row

/-! The joint and product readings use the same temperature for the spins and both bond tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity

open StatisticalMechanics PhaseDiagram MeasureTheory
open Stress.Fixed.Construction
open Stress.Fixed.Gap.Arm (BondState)
open Scaling.Equator.Window.Ramp.Budget.Trial
open Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
open Exclusion.Delete.Single (likelihood)

variable {A B : Finset Site}

/-- The bond observations use the same coupling as the sampled spins. -/
abbrev kernel (β : Length.Band) (u : BondState A) := likelihood (fun _ => (β:ℝ)) u

def coupled (β : Length.Band) (μ : Spatial.Law) (u : BondState A) (v : BondState B)
    (F : Shift.Pair) :=
  ∫ σ, kernel β u σ * kernel β v σ * F σ σ ∂μ.toMeasure

def separate (β : Length.Band) (μ : Spatial.Law) (u : BondState A) (v : BondState B)
    (F : Shift.Pair) :=
  ∫ σ, ∫ τ, kernel β u σ * kernel β v τ * F σ τ ∂μ.toMeasure ∂μ.toMeasure

def Contract (β : Length.Band) (γ C : ℝ) (K : ℕ) : Prop :=
  ∀ (x : Site) (Λ : Finset Site) (r n a b : ℕ), 1 ≤ r → r ≤ a → K*a ≤ b → b ≤ n →
    move x (box n) ⊆ Λ →
    let μ := XY.freeLaw β Λ
    let U := move x (box r)
    let V := Λ \ move x (box (n-1))
    let A := move x (box a)
    let B := Λ \ move x (box (b-1))
    ∀ (u : BondState A) (v : BondState B),
      coupled β μ u v (fun _ _ => 1) ≤ 2 * separate β μ u v (fun _ _ => 1) ∧
      (¬ Arm.Bad U (move x (cubeWall a)) u → ¬ Arm.Bad V (move x (cubeWall b)) v →
        ∀ F : Shift.Pair, Shift.Test U V F → (∀ σ τ, 0 ≤ F σ τ) →
          |coupled β μ u v F - separate β μ u v F| ≤
            C * ((a:ℝ)/b)^(2*γ) * separate β μ u v F)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity
end
