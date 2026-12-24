module

public import ONModel3D.Definition.HomogeneousField
public import ONModel3D.StatisticalMechanics.FiniteVolume
public import ONModel3D.StatisticalMechanics.Translation
public import ONModel3D.StatisticalMechanics.LeeYang.Comparison

/-! Free finite regions with site fields and one-coordinate penalties.
A single component is kept free of both. The penalties lower the weight
of the other components, so the free component remains distinguished for
the covariance comparison. Windows are local changes of the two profiles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField

open Filter MeasureTheory
open scoped InnerProductSpace Topology

variable {N : ℕ+}

/-- One real coefficient for each site and spin component. -/
abbrev Profile (N : ℕ+) : Type := Site → Fin N → ℝ

/-- The unit spin along a coordinate. -/
def unit (e : Fin N) : Spin N :=
  ⟨EuclideanSpace.single e 1, by simp⟩

/-- Graph distance from the origin. -/
def length (x : Site) : ℝ := ∑ i, |(x i : ℝ)|

/-- The linear field `w` and the quadratic penalty `A` inside `Λ`. -/
def source (Λ : Finset Site) (w A : Profile N) (η : Pattern N Λ) : ℝ :=
  ∑ x : ↥Λ, ∑ j, (w x.val j * (η x).val j - A x.val j * ((η x).val j)^2)

/-- Exponent of the free region with its internal bonds. -/
def action (β : ℝ) (Λ : Finset Site) (w A : Profile N) (η : Pattern N Λ) : ℝ :=
  β * (∑ b ∈ incidentBonds Λ,
    ⟪field Λ 0 η b.1, field Λ 0 η (b.1 + Pi.single b.2 1)⟫_ℝ) + source Λ w A η

/-- Neither term touches the component `a`, and the field along `e` exceeds the
slope of the penalty by `κ` at every site. -/
structure Admissible (a e : Fin N) (κ : ℝ) (w A : Profile N) : Prop where
  axis_field : ∀ x, w x a = 0
  axis_pin : ∀ x, A x a = 0
  pin_nonneg : ∀ x j, 0 ≤ A x j
  mass : ∀ x, κ ≤ w x e - 2 * A x e

/-- The homogeneous field along one coordinate. -/
def axial (e : Fin N) (h : ℝ) : Profile N := fun _ j => if j = e then h else 0

/-- Translate a profile so that the origin is read at `x`. -/
def moved (x : Site) (z : Profile N) : Profile N := fun y => z (y - x)

/-- Logarithm of the partition function of the free region. -/
def pressure (β : ℝ) (Λ : Finset Site) (w A : Profile N) : ℝ :=
  Real.log (LeeYang.partition (action β Λ w A))

/-- Logarithm of the expected window factor in the homogeneous field. -/
def gain (β : ℝ) (e : Fin N) (h : ℝ) (Λ : Finset Site) (z l : Profile N) : ℝ :=
  pressure β Λ (axial e h + z) l - pressure β Λ (axial e h) 0

/-- A change of size `r` on `S` away from the component `a`. -/
structure IsWindow (a : Fin N) (r : ℝ) (S : Finset Site) (z l : Profile N) : Prop where
  axis_field : ∀ x, z x a = 0
  axis_pin : ∀ x, l x a = 0
  field_le : ∀ x j, |z x j| ≤ r
  pin_mem : ∀ x j, l x j ∈ Set.Icc 0 r
  field_support : ∀ x ∉ S, z x = 0
  pin_support : ∀ x ∉ S, l x = 0

/-- The exponent of the window as a function of the whole configuration. -/
def windowSource (S : Finset Site) (z l : Profile N) : C(SpinConfiguration N, ℝ) where
  toFun σ := ∑ x ∈ S, ∑ j, (z x j * (σ x).val j - l x j * ((σ x).val j)^2)
  continuous_toFun := by
    have hc (x : Site) (j : Fin N) : Continuous fun σ : SpinConfiguration N => (σ x).val j :=
      (EuclideanSpace.proj j).continuous.comp
        (continuous_subtypeVal.comp (continuous_apply x))
    exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun j _ =>
      (continuous_const.mul (hc x j)).sub (continuous_const.mul ((hc x j).pow 2))

/-- The positive window factor. -/
def windowTest (S : Finset Site) (z l : Profile N) : C(SpinConfiguration N, ℝ) where
  toFun σ := Real.exp (windowSource S z l σ)
  continuous_toFun := (windowSource S z l).continuous.rexp

/-- The conditional expectation in the field for one exterior configuration. -/
def fieldResample (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site)
    (F : C(SpinConfiguration N, ℝ)) (σ : SpinConfiguration N) : ℝ :=
  fieldExpectation β e h Λ (fun x => (σ x).val) fun η => F (fillRegion Λ σ η)

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField
end
