module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The table of all coordinates outside the plane, moderate.md, section 四. A law of the
table comes with the conditional magnetizations `mag` and the conditional differences
`two` of the two-point functions. The two integrations by parts in one coordinate are the
only input of the triangular square inequality of center/triangular.md, (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory

/-- One real number for every site and every coordinate outside the plane. -/
abbrev Table (I C : Type) := I × C → ℝ

variable {I C : Type}

def Cube (z : Table I C) : Prop := ∀ κ, |z κ| ≤ 1

/-- Measurable, and bounded on the cube. -/
structure Tame (f : Table I C → ℝ) : Prop where
  measurable : Measurable f
  bounded : ∃ K, ∀ z, Cube z → |f z| ≤ K

/-- The values depend only on the coordinates in `S`. -/
def Reads {X : Type*} (S : Finset (I × C)) (f : Table I C → X) : Prop :=
  ∀ z z' : Table I C, (∀ κ ∈ S, z κ = z' κ) → f z = f z'

variable [Fintype I] [Fintype C]

/-- The law of the table and the conditional readings in the plane. -/
structure Data (I C : Type) where
  law : Measure (Table I C)
  mag : I → Table I C → ℝ
  two : I → I → Table I C → ℝ
  link : I → I → ℝ
  field : I → ℝ
  ease : I → ℝ

namespace Data

variable (D : Data I C)

/-- The derivative of the visible energy in the coordinate `κ`. -/
def drift (κ : I × C) (z : Table I C) : ℝ :=
  ∑ y, D.link κ.1 y * z (y, κ.2) - 2 * D.ease κ.1 * z κ

def source (κ : I × C) (z : Table I C) : ℝ :=
  D.mag κ.1 z * D.drift κ z - z κ * (∑ y, D.link κ.1 y * D.mag y z + D.field κ.1)

def sourceTwo (x : I) (κ : I × C) (z : Table I C) : ℝ :=
  D.two x κ.1 z * D.drift κ z -
    z κ * (∑ y, D.link κ.1 y * D.two x y z + D.field κ.1 * D.mag x z)

/-- The reading `R` of center/triangular.md which belongs to the function `w` of the
coordinate `κ`. -/
def flux (κ : I × C) (w w' : Table I C → ℝ) (z : Table I C) : ℝ :=
  -(D.mag κ.1 z * w' z + w z * D.source κ z)

/-- The part of the square which is kept. -/
def cost (κ : I × C) (w w' : Table I C → ℝ) (z : Table I C) : ℝ :=
  D.two κ.1 κ.1 z * w' z ^ 2 + D.field κ.1 * D.mag κ.1 z * w z ^ 2

end Data

variable [DecidableEq I] [DecidableEq C]

/-- `w'` is the derivative of `w` in the coordinate `κ`. In the other coordinates both are
only measurable. -/
structure Smooth (κ : I × C) (w w' : Table I C → ℝ) : Prop where
  tame : Tame w
  tame' : Tame w'
  deriv : ∀ z, HasDerivAt (fun t => w (Function.update z κ t)) (w' z) (z κ)

structure Data.Valid (D : Data I C) : Prop where
  probability : IsProbabilityMeasure D.law
  cube : ∀ᵐ z ∂D.law, Cube z
  link_comm : ∀ i j, D.link i j = D.link j i
  link_self : ∀ i, D.link i i = 0
  link_nonneg : ∀ i j, 0 ≤ D.link i j
  field_nonneg : ∀ i, 0 ≤ D.field i
  ease_nonneg : ∀ i, 0 ≤ D.ease i
  measurable_mag : ∀ i, Measurable (D.mag i)
  mag_nonneg : ∀ i z, 0 ≤ D.mag i z
  mag_le_one : ∀ i z, D.mag i z ≤ 1
  measurable_two : ∀ i j, Measurable (D.two i j)
  two_comm : ∀ i j z, D.two i j z = D.two j i z
  two_nonneg : ∀ i j z, 0 ≤ D.two i j z
  two_le_one : ∀ i j z, D.two i j z ≤ 1
  two_le : ∀ z (g : I → ℝ), ∑ i, ∑ j, g i * g j * D.two i j z ≤ (∑ i, g i * D.mag i z) ^ 2
  parts : ∀ κ (φ φ' : Table I C → ℝ), Smooth κ φ φ' →
    ∫ z, (D.mag κ.1 z * φ' z + φ z * D.source κ z) ∂D.law = 0
  partsTwo : ∀ x κ (φ φ' : Table I C → ℝ), Smooth κ φ φ' →
    ∫ z, (D.two x κ.1 z * φ' z + φ z * D.sourceTwo x κ z) ∂D.law = 0

/-- The uniform law on the interval from `-1` to `1`. -/
def uniform : Measure ℝ := (2 : ENNReal)⁻¹ • volume.restrict (Set.Ioc (-1) 1)

/-- The uniform law on the cube. -/
def base (I C : Type) [Fintype I] [Fintype C] : Measure (Table I C) :=
  Measure.pi fun _ : I × C => uniform

/-- Keep the coordinates in `S` and average over the others. -/
def marginal (S : Finset (I × C)) (f : Table I C → ℝ) (z : Table I C) : ℝ :=
  ∫ u, f (S.piecewise z u) ∂base I C

/-- The conditional mean given the coordinates in `S` for the law of density `ρ`. -/
def expect (ρ : Table I C → ℝ) (S : Finset (I × C)) (f : Table I C → ℝ) (z : Table I C) : ℝ :=
  marginal S (fun y => f y * ρ y) z / marginal S ρ z

omit [DecidableEq I] [DecidableEq C] in
/-- Every row lies in the open unit ball. -/
def Inside (z : Table I C) : Prop := ∀ i, ∑ k, z (i, k) ^ 2 < 1

omit [DecidableEq I] [DecidableEq C] in
/-- The law has the bounded density `ρ`, and `ρ` times the magnetization has a continuous
positive lower bound inside the balls. -/
structure Density (D : Data I C) (ρ : Table I C → ℝ) (floor : I → Table I C → ℝ) : Prop where
  measurable : Measurable ρ
  nonneg : ∀ z, 0 ≤ ρ z
  bounded : ∃ K, ∀ z, ρ z ≤ K
  law_eq : D.law = (base I C).withDensity fun z => ENNReal.ofReal (ρ z)
  inside : ∀ z, ρ z ≠ 0 → Inside z
  continuous_floor : ∀ i, Continuous (floor i)
  floor_nonneg : ∀ i z, 0 ≤ floor i z
  floor_le : ∀ i z, floor i z ≤ ρ z * D.mag i z
  floor_pos : ∀ i z, Inside z → 0 < floor i z

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end
