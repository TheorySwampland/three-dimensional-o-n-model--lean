module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Gram

/-! A two-copy measurement at the magnetic wall. The ordinary mean
converges strongly and the response is specified by separated trials. -/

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

open Thermal.Dose.Neutral.Dipole (vacuum)
open Thermal.Dose.Neutral.Replica (Square)
open Angular.Lattice (Probe Angle DoubleAngle)
namespace Response

variable {ι : Type*} {l : Filter ι}

def point (K : Kernel 2) (Δ : ℝ) (q : Fin n → Bool) (z : Config 2 n) :=
  (∏ i, mass Δ (z i)) • cosine K Δ z q

def moment (x : Magnetic K Δ) (q : Fin n → Bool) (z : Config 2 n) :=
  ⟪x,point K Δ q z⟫_ℝ

structure Data (ι : Type*) where
  probe : ι → Probe
  mean : ι → Angle →L[ℝ] ℝ
  read : ι → Angle →L[ℝ] ℝ
  pair : ι → DoubleAngle →L[ℝ] ℝ

structure Source (l : Filter ι) (A : Data ι) (x : Magnetic K Δ) : Prop where
  split : ∀ i a b, A.pair i (Lattice.tensor a b) =
    (Real.sqrt 2)⁻¹ * (A.mean i a * A.read i b - A.read i a * A.mean i b)
  sign : ∀ᶠ i in l, ∀ B : DoubleAngle, Square B → A.pair i B ≤ 0
  strong : ∀ D : Set (Point 2), IsCompact D → (∀ z ∈ D, z ≠ 0 ∧ radius z < 1) →
    ∀ {n : ℕ} (q : Fin n → Bool),
      Strong l D (interior D) (fun i z => A.mean i ((A.probe i).mode q z))
        (moment (vacuum K Δ) q)
  probed : ∀ D : Set (Point 2), IsCompact D → (∀ z ∈ D, z ≠ 0 ∧ radius z < 1) →
    ∀ {n : ℕ} (q : Fin n → Bool),
      Probed l D (interior D) (fun i z => A.read i ((A.probe i).mode q z))
        (moment x q)

end Response

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
