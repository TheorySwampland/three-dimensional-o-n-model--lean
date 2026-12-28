module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Definition.Template
public import Mathlib.Algebra.Order.Round

/-!
# Lattice insertions at fixed and varying widths

A choice of width may depend on the slot and on the cubic type.
Only the stress test is integrated in the last definition. Its magnetic
factors are already smeared with their own tests.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

/-- A prescription for one cubic part of one tensor slot. -/
inductive Width
  /-- Keep the reference template at its original fixed width. -/
  | reference
  /-- Use the slow factor at the growing width. -/
  | growing (R : ℕ → ℕ+)
  /-- Use the inverse leading coefficient, also valid for bounded widths. -/
  | calibrated (R : ℕ → ℕ+)

/-- Widths in physical units tend to zero. Only the second prescription
requires the number of lattice steps to diverge. -/
def Fits (D : Calibration) (a : ℕ → Spacing) : Width → Prop
  | .reference => True
  | .growing R => Tendsto R atTop atTop ∧
      Tendsto (fun k => (a k).val * (R k).val) atTop (𝓝 (0 : ℝ))
  | .calibrated R => (∀ᶠ k in atTop, D.cutoff ≤ (R k).val) ∧
      Tendsto (fun k => (a k).val * (R k).val) atTop (𝓝 (0 : ℝ))

/-- The inverse spacing rounded to the nearest integer. -/
def resolution (a : Spacing) : ℕ :=
  (round a.val⁻¹).toNat

/-- Physical scaling and the common denominator for one cubic type. -/
def multiplier (D : Calibration) (a : Spacing) (c : Part) : ℝ :=
  -a.val⁻¹ ^ 3 / D.factor c (resolution a)

/-- Split a tensor test into its two cubic components. The face weights
in `stress` automatically discard the trace of the diagonal part. -/
def component (A : Tensor) : Part → Tensor
  | .diagonal => Matrix.diagonal A.diag
  | .shear => A - Matrix.diagonal A.diag

/-- Evaluation at the origin. All polarizations of the same cubic type
use the same scalar, determined from the fixed polarization. -/
def readPart (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration) (a : Spacing)
    (k : ℕ) (A : Tensor) (c : Part) (W : Width) : Observable :=
  let read := fun R : ℕ+ => template Δ B z R (component A c)
  let value := match W with
    | .reference => read (D.base c)
    | .growing R => D.factor c (R k).val • read (R k)
    | .calibrated R =>
      (D.coefficient c (template Δ B z (R k) (polarization c)))⁻¹ • read (R k)
  multiplier D a c • value

/-- The two readings together give a single tensor insertion. -/
def readTensor (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration) (a : Spacing)
    (k : ℕ) (A : Tensor) (W : Part → Width) : Observable :=
  readPart Δ B z D a k A .diagonal (W .diagonal) +
    readPart Δ B z D a k A .shear (W .shear)

/-- A continuum label after removing the scalar coefficient of a local test. -/
inductive Label
  /-- A real component of the magnetic field. -/
  | spin (i : Fin 2)
  /-- The contraction of the stress tensor with A. -/
  | tensor (A : Tensor)

/-- One lattice insertion in a separated moment. -/
inductive Slot
  /-- A point spin in the original magnetic normalization. -/
  | spin (i : Fin 2)
  /-- A tensor contraction with independent width prescriptions. -/
  | tensor (A : Tensor) (W : Part → Width)
  /-- A fixed local observable in one of the two cubic types. -/
  | probe (c : Part) (X : Observable)

/-- The schedules and the observables allowed along a given mesh. -/
def Allowed (D : Calibration) (a : ℕ → Spacing) : Slot → Prop
  | .spin _ => True
  | .tensor A W => A.IsSymm ∧ ∀ c, Fits D a (W c)
  | .probe c X => Admissible c X

/-- The limiting tensor is independent of the choice of widths. -/
def label : Slot → Label
  | .spin i => .spin i
  | .tensor A _ => .tensor A
  | .probe c _ => .tensor (polarization c)

/-- A probe of vanishing leading coefficient has zero separated limit. -/
def coefficient (D : Calibration) : Slot → ℝ
  | .probe c X => D.coefficient c X
  | _ => 1

/-- Lattice reading at the origin. A minus sign is included for both the
probe and the six-pair convention through the common multiplier. -/
def reading (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration)
    (a : Spacing) (k : ℕ) : Slot → Observable
  | .spin i => fun σ => (z a).val * (σ 0).val i
  | .tensor A W => readTensor Δ B z D a k A W
  | .probe c X => multiplier D a c • X

/-- A finite word evaluated at its lattice centers. -/
def word (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) (a : Spacing) (k : ℕ)
    {n : ℕ} (s : Fin n → Slot) (x : Fin n → Site) : ℝ :=
  ∫ σ, ∏ i, reading Δ B z D a k (s i)
    (QFTInfra.Lattice.MaximalCorrelation.translate (x i) σ) ∂ν.toMeasure

/-- One smeared stress with any number of magnetic tests. -/
def smeared (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration) (a : Spacing)
    (k : ℕ) (W : Part → Width) {n : ℕ} (f : Fin n → SpinTest 2)
    (A : Point 2 → Tensor) : ℝ :=
  ∑' x : Site, a.val ^ 3 * ∫ σ,
    readTensor Δ B z D a k (A (position a x)) W
      (QFTInfra.Lattice.MaximalCorrelation.translate x σ) *
        (∏ i, (z a).val * S a σ (f i)) ∂ν.toMeasure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
