module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.PNat.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# The nearest-neighbor O(N) ferromagnet on the cubic lattice

The spin dimension is any positive integer. In dimension one the unit sphere has
two points. The interaction has unit strength and the external field is zero.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D

open Filter MeasureTheory
open scoped BigOperators InnerProductSpace Topology

/-- A site of the three-dimensional unit lattice. -/
abbrev Site : Type := Fin 3 → ℤ

/-- The cube of integer radius `r` centered at the origin. -/
def box (r : ℕ) : Finset Site :=
  Fintype.piFinset fun _ => Finset.Icc (-(r : ℤ)) r

/-- The internal Euclidean space of an N-component spin. -/
abbrev SpinSpace (N : ℕ+) : Type := EuclideanSpace ℝ (Fin N)

/-- A unit spin, including the two signs when N is one. -/
abbrev Spin (N : ℕ+) : Type := ↥(Metric.sphere (0 : SpinSpace N) 1)

/-- The normalized orthogonally invariant surface measure on the spin sphere. -/
def sphereLaw (N : ℕ+) : Measure (Spin N) :=
  let surface := (volume : Measure (SpinSpace N)).toSphere
  (surface Set.univ)⁻¹ • surface

/-- Positive spin dimension ensures that the sphere has positive finite area. -/
instance instIsProbabilityMeasureSphereLaw (N : ℕ+) : IsProbabilityMeasure (sphereLaw N) where
  measure_univ := by
    let _ : Nonempty (Fin (N : ℕ)) := ⟨⟨0, N.pos⟩⟩
    rw [sphereLaw, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (mt Measure.measure_univ_eq_zero.mp
      (Measure.toSphere_ne_zero _)) (measure_ne_top _ _)

/-- Spins at the sites of a finite region. -/
abbrev Pattern (N : ℕ+) (Λ : Finset Site) : Type := ↥Λ → Spin N

/-- A spin at each site of the infinite lattice. -/
abbrev SpinConfiguration (N : ℕ+) : Type := Site → Spin N

variable {N : ℕ+}

/-- A positive coordinate direction indexes each unoriented bond once.
Include every bond with at least one endpoint in the region. -/
def incidentBonds (Λ : Finset Site) : Finset (Site × Fin 3) :=
  let outgoing := Λ ×ˢ (Finset.univ : Finset (Fin 3))
  outgoing ∪ outgoing.image (fun e => (e.1 - Pi.single e.2 1, e.2))

/-- Boltzmann weight with exterior vectors `b`. Zero exterior vectors remove
all crossing bonds. Unit exterior vectors retain the boundary interaction. -/
def weight (β : ℝ) (Λ : Finset Site) (b : Site → SpinSpace N) (η : Pattern N Λ) : ℝ :=
  let u : Site → SpinSpace N := fun x => if hx : x ∈ Λ then (η ⟨x, hx⟩).val else b x
  Real.exp (β * ∑ e ∈ incidentBonds Λ, ⟪u e.1, u (e.1 + Pi.single e.2 1)⟫_ℝ)

/-- Expectation with respect to the normalized finite-volume Gibbs law. -/
def finiteExpectation (β : ℝ) (Λ : Finset Site) (b : Site → SpinSpace N)
    (F : Pattern N Λ → ℝ) : ℝ :=
  let base := Measure.pi fun _ : ↥Λ => sphereLaw N
  (∫ η, F η * weight β Λ b η ∂base) / (∫ η, weight β Λ b η ∂base)

/-- Replace the spins inside the region and leave all exterior spins intact. -/
def fillRegion (Λ : Finset Site) (σ : SpinConfiguration N) (η : Pattern N Λ) :
    SpinConfiguration N :=
  fun x => if hx : x ∈ Λ then η ⟨x, hx⟩ else σ x

/-- The Dobrushin–Lanford–Ruelle equations. Resampling any finite region
preserves every continuous cylinder expectation. The test may read exterior spins. -/
def IsGibbsState (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (Λ S : Finset Site) (F : C(Pattern N S, ℝ)),
    let read : SpinConfiguration N → ℝ := fun σ => F (fun i => σ i.val)
    (∫ σ, read σ ∂ν.toMeasure) =
      ∫ σ, finiteExpectation β Λ (fun x => (σ x).val)
        (fun η => read (fillRegion Λ σ η)) ∂ν.toMeasure

/-- Invariance of the full spin law under every lattice translation. -/
def IsTranslationInvariant (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ a : Site, MeasurePreserving (fun σ : SpinConfiguration N => fun x => σ (a + x))
    ν.toMeasure ν.toMeasure

/-- Onset of nonzero bulk magnetization in a translation-invariant Gibbs state.
A free finite box has zero mean spin at every inverse temperature. -/
def criticalBeta (N : ℕ+) : ℝ :=
  sInf {β : ℝ | 0 < β ∧ ∃ ν : ProbabilityMeasure (SpinConfiguration N),
    IsTranslationInvariant ν ∧ IsGibbsState β ν ∧ (∫ σ, (σ 0).val ∂ν.toMeasure) ≠ 0}

/-- Read a finite test in the centered free cube. The default value is used
only until the growing cube contains the entire test region. -/
def freeExpectation (β : ℝ) (r : ℕ) (S : Finset Site) (F : C(Pattern N S, ℝ)) : ℝ :=
  if h : S ⊆ box r then
    finiteExpectation (N := N) β (box r) 0 fun η => F (fun i => η ⟨i.val, h i.property⟩)
  else 0

/-- Local weak convergence of the free cubes through all integer radii. -/
def IsFreeBoundaryState (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (S : Finset Site) (F : C(Pattern N S, ℝ)),
    Tendsto (fun r => freeExpectation β r S F) atTop
      (𝓝 (∫ σ, F (fun i => σ i.val) ∂ν.toMeasure))

/-- A critical free-box limit. The Gibbs property is a separate conclusion. -/
abbrev CriticalState (N : ℕ+) : Type :=
  {ν : ProbabilityMeasure (SpinConfiguration N) // IsFreeBoundaryState (criticalBeta N) ν}

end QFTModel.ONModel3D
end
