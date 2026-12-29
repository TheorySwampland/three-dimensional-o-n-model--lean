module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier.Factor

/-! Join two readings without rescaling either set of positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

def join (K : Kernel 2) (Δ : ℝ) {n m : ℕ} (q : Fin n → Bool) (p : Fin m → Bool)
    (x : Config 2 n) (y : Config 2 m) : Magnetic K Δ :=
  (1/2:ℝ) • (cosine K Δ (Fin.append x y) (Fin.append q p) +
    cosine K Δ (Fin.append x y) (Fin.append (fun i => !(q i)) p))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial
end
