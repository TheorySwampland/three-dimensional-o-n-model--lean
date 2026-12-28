module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Shift.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial.Average

/-! # Comparison on one pair of separated bond tables -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity

open StatisticalMechanics PhaseDiagram MeasureTheory
open Stress.Fixed.Construction
open Stress.Fixed.Gap.Arm (BondState kernel)
open NonGaussian (betaChi)

variable {A B : Finset Site}

def coupled (μ : Spatial.Law) (u : BondState A) (v : BondState B) (F : Shift.Pair) :=
  ∫ σ, kernel u σ * kernel v σ * F σ σ ∂μ.toMeasure

def separate (μ : Spatial.Law) (u : BondState A) (v : BondState B) (F : Shift.Pair) :=
  ∫ σ, ∫ τ, kernel u σ * kernel v τ * F σ τ ∂μ.toMeasure ∂μ.toMeasure

def Contract (γ C : ℝ) (K : ℕ) : Prop :=
  ∀ (x : Site) (Λ : Finset Site) (r n a b : ℕ), 1 ≤ r → r ≤ a → K*a ≤ b → b ≤ n →
    move x (box n) ⊆ Λ →
    let μ := XY.freeLaw betaChi Λ
    let U := move x (box r)
    let V := Λ \ move x (box (n-1))
    let A := move x (box a)
    let B := Λ \ move x (box (b-1))
    ∀ (u : BondState A) (v : BondState B),
      coupled μ u v (fun _ _ => 1) ≤ 2 * separate μ u v (fun _ _ => 1) ∧
      (¬ Arm.Bad U (move x (cubeWall a)) u → ¬ Arm.Bad V (move x (cubeWall b)) v →
        ∀ F : Shift.Pair, Shift.Test U V F → (∀ σ τ, 0 ≤ F σ τ) →
          |coupled μ u v F - separate μ u v F| ≤
            C * ((a:ℝ)/b)^(2*γ) * separate μ u v F)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
end
