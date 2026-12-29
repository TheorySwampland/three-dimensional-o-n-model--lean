module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Power

/-! One nearest-neighbor step on a finite graph and in the actual
infinite lattice. The exterior test remains arbitrary throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route

open StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Thermal Thermal.Heat
open Thermal.Bond.Single.Germ
open NonGaussian (betaChi)
open Filter MeasureTheory
open scoped Topology

def FiniteStep (β δ C : ℝ) : Prop :=
  ∀ {I E : Type} [Fintype I] [Fintype E] (q : E → Charge I) (p r : Charge I) (i : E),
    let w := XY.fourier q (fun _ => β)
    let b := C * ((mark w p r)^(1-δ) + (mark w p (q i))^(1-δ))
    mark w p (r * q i) ≤ b ∧ mark w p (r / q i) ≤ b

def Step (ν : Bond.State) (δ C : ℝ) : Prop :=
  ∀ (p q : Site) (e : LatticeBond) (x y : Site), (q = e.1 ∨ q = target e) →
    let b := C * ((mixedCov ν (link p q) (link x y))^(1-δ) +
      (mixedCov ν (bondValue 2 e) (link x y))^(1-δ))
    (q = e.1 → mixedCov ν (link p (target e)) (link x y) ≤ b) ∧
    (q = target e → mixedCov ν (link p e.1) (link x y) ≤ b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route
end
