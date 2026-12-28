module

public import ONModel3D.QuantumFieldTheory.Infrastructure.Axiom.OsterwalderSchrader.Schwinger
public import ONModel3D.QuantumFieldTheory.Infrastructure.Axiom.Wightman.ScalarField

/-!
# Wick rotation and the reverse Schwinger constructor

Each forward statement asks for `IsWickPair`. The reverse statement
also identifies the Euclidean family with `constructSchwinger`.
[Pairing](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/verification/comparator/Definitions.lean#L352-L363)
and [reverse map](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/verification/comparator/Definitions.lean#L443-L471).
-/

/-
Adapted from OSReconstruction, verification/comparator/Definitions.lean,
revision cf0904e34a7c146a9f312f601e3707dca4a87697.
Copyright (c) 2025 ModularPhysics Contributors. All rights reserved.
Released under Apache 2.0 license. Both operations use the common geometry
and the distribution types of the two axiom systems.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.Reconstruction.WickRotation

open QFTInfra.Foundation QFTInfra.Foundation.Tube
open QFTInfra.Axiom.OsterwalderSchrader (SchwingerFamily ZeroTest)
open QFTInfra.Axiom.Wightman (WightmanFamily HasBoundaryValue)
open MeasureTheory
open scoped Classical

/-- Wick substitution on each point. Spatial coordinates stay real. -/
def wickRotate {d n : ℕ} (x : Config d n) : ComplexConfig d n :=
  fun k μ => if μ = 0 then Complex.I * (x k 0 : ℂ) else (x k μ : ℂ)

/-- One kernel at each order gives both the distributional boundary value
on all Schwartz tests and the Euclidean pairing on tests flat at collisions. -/
def IsWickPair {d : ℕ} (S : SchwingerFamily d) (W : NPointFamily d) : Prop :=
  ∀ n, ∃ F : ComplexConfig d n → ℂ,
    DifferentiableOn ℂ F (forwardTube d n) ∧ HasBoundaryValue F (W n) ∧
    ∀ f : ZeroTest d n, S n f = ∫ x : Config d n, F (wickRotate x) * f.val x

variable {d : ℕ} [NeZero d] (R : WightmanFamily d)

/-- Holomorphic continuation of the kernel selected by the R data.
Agreement is required at every point of the original tube. -/
def IsExtension (n : ℕ) (F : ComplexConfig d n → ℂ) : Prop :=
  DifferentiableOn ℂ F (permutedExtendedTube d n) ∧
    ∀ z ∈ forwardTube d n, F z = (R.analytic n).choose z

/-- Select an extension if one exists, using the zero function otherwise.
This defines the operation without an extension hypothesis on R. -/
def extendedKernel (n : ℕ) : ComplexConfig d n → ℂ :=
  if h : ∃ F, IsExtension R n F then h.choose else 0

/-- Select one common translation into the extended domain. The value
outside the union of its translates is zero. -/
def translatedKernel {n : ℕ} (z : ComplexConfig d n) : ℂ :=
  if h : ∃ b : Fin (d + 1) → ℂ, (fun i => z i + b) ∈ permutedExtendedTube d n then
    extendedKernel R n (fun i => z i + h.choose)
  else 0

/-- The fixed reverse transform on all zero-diagonal Schwartz tests. -/
def constructSchwinger : SchwingerFamily d :=
  fun n f => ∫ x : Config d n, translatedKernel R (wickRotate x) * f.val x

end QFTInfra.Reconstruction.WickRotation
end
