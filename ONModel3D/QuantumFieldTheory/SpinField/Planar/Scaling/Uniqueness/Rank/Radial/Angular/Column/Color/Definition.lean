module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Signal

/-! Fix the common spin color on the two inserted legs and keep
the full Fourier expansion of the incoming sheet. -/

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

variable {s : ℝ}

def pairWord {p : Location} (h : Place s (two p)) (a : Sheet) (i : Fin 2)
    (l : Spin.Color a.n) : Stress.Insertion.Radial.Word :=
  ((h.slice ![true,false]).push a).word (Fin.append ![i,i] l)

def pairBasis (K : Kernel 2) (Δ : ℝ) {p : Location} (h : Place s (two p)) (a : Sheet)
    (i : Fin 2) :=
  ∑ l : Spin.Color a.n, (product a.q l).re • basis (magneticExtension K) Δ (pairWord h a i l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
