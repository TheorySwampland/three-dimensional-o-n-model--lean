module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Polar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Orbit

/-! The reflected slice is the formal adjoint of the signed operation.
The paired orbit controls every finite sum. On real words the four
oriented Gram entries give the adjunction on the entire space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

variable {a : Sheet} {P : Slice s} {d : Fin P.n → ℝ} {b : Fin a.n → ℝ} {C : ℝ}

theorem signed_bound (hd : 1/2 < Δ) (hC : 1 ≤ C) (g : Geometry K Δ)
    (he : Estimate K Δ) (hp : Ready Δ C P d) {I : Type} [Fintype I]
    (w : I → Sheet) (c : I → ℝ) :
    ‖∑ i, c i • signed K Δ (P.push (w i))‖ ≤
      price Δ C d * ‖∑ i, c i • signed K Δ (w i)‖ := by
  refine exchange (signed K Δ) P.push P.mirror.push (hp.price_pos hC)
    (orbit hd hC g he hp) ?_ w c
  intro a b
  rw [signed_gram g,signed_gram g,P.adjoint g]

theorem Action.adjoint (A : Action K Δ P) (B : Action K Δ P.mirror) (g : Geometry K Δ)
    (x y : Magnetic K Δ) : ⟪A.map x,y⟫_ℝ = ⟪x,B.map y⟫_ℝ := by
  refine A.transfer B ?_ x y
  intro a b
  rw [A.entry g,B.acts,real_inner_smul_right,inner_add_right,real_left g,real_left g]
  simp only [P.adjoint g]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
