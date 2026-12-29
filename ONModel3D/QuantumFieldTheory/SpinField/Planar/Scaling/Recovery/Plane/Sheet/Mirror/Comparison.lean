module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Mirror

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror

open Filter MeasureTheory Set
open StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Stiffness.Markov (level lower upper mirror reindex)
open Scaling.Equator.Plane (Bit)
open Scaling.Equator.Plane.Bridge
open Scaling.Equator.Loop.Time
open scoped ComplexConjugate ComplexInnerProductSpace

open Time (Bounded readLp readLp_ae project bounded_memLp)
open Light.Plane (Whole)

variable {ν : ProbabilityMeasure Config} {s t : Finset Bit}

open Light.Plane (step step_norm step_vacuum step_positive)
open MatrixAction (action action_bound)
open scoped Matrix.Norms.L2Operator Real

attribute [local irreducible] MatrixAction.action
local notation "Ω(" v ")" => UniqueCFT.Entropy.Planar.vacuum face (ProbabilityMeasure.toMeasure v)

variable (hν : IsFreeBoundaryState betaChi ν) {j : Fin 3} {b : Bool} {m : ℤ}

/-- The padded comparison holds for actual complex digit matrices.
The extra time depends only on the middle gap and the slab height. -/
theorem comparison (hj : j ≠ 0) {u : Finset Bit}
    {A : Matrix (Row s) (Row s) ℂ} {T : Matrix (Row t) (Row t) ℂ} {B : Matrix (Row u) (Row u) ℂ}
    (hA : ‖A‖ ≤ 1) (hT : ‖T‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (hs : ∀ x ∈ area s, if b then m+1 ≤ x j else x j ≤ m-1)
    (ht : ∀ x ∈ area t, if b then m+1 ≤ x j else x j ≤ m-1)
    (hu : ∀ x ∈ area u, if b then m+1 ≤ x j else x j ≤ m-1)
    {l r w : ℕ} (hl : 0 < l) (hr : 0 < r) (D : Time.SlabRead (2*w))
    (hD : Measurable[observed 2 (half (!b) j m)] D.value) :
    let n := l+r+w
    let x := (action hν A).adjoint (Ω(ν))
    let y := action hν B (Ω(ν))
    let L := slab hν (2*w) D.value D.measurable D.bound
    ‖⟪x,(step hν ^ l) (L ((step hν ^ r) (action hν T ((step hν ^ n) y))))⟫ -
      ⟪x,(step hν ^ n) (action hν T ((step hν ^ r) (L ((step hν ^ l) y))))⟫‖ ≤
      √(∫ σ, |D.value σ - D.value (shift (Pi.single 0 (4*r+2*w:ℕ)) σ)|^2 ∂ν.toMeasure) :=
  Time.padded_compare hj (Assembly.tested hν A hA b hj m hs)
    (Assembly.tested hν T hT b hj m ht) (Assembly.tested hν B hB b hj m hu)
    hl hr D D hD hD

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror
end
