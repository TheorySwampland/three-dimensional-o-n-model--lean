module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Definition
public import Mathlib.Algebra.Order.Round

/-!
# The current from spin pairs of intermediate length

In S20 the displacement in lattice units diverges while its physical
length vanishes. The direction need not converge. The strength of a
pair is read from lattice correlations at its own scale. S21 treats
one current in the presence of arbitrary magnetic coincidences.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting

open Critical.Interaction hiding radius
open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

/-- The actual integer displacement, in lattice units. -/
def displacement (ξ : Site) : Point 2 := fun i => (ξ i : ℝ)

/-- S20 uses the spin dot product and the current measurement at the
ceiling of the length. The starting site precedes the endpoint in the determinant. -/
def pair (ν : ProbabilityMeasure (SpinConfiguration 2)) (ξ x : Site)
    (σ : SpinConfiguration 2) : ℝ :=
  let r := radius (displacement ξ)
  let det := (σ x).val 0 * (σ (x + ξ)).val 1 - (σ x).val 1 * (σ (x + ξ)).val 0
  4 * Real.pi * axialCoefficient ν 0 ⌈r⌉₊ / (r ^ 2 * twoPoint ν ξ) * det

/-- A current slot can be read on a positive unit bond or a sequence
of longer directed pairs. The choice is independent in each slot. -/
inductive Probe where
  /-- The physical nearest-neighbor current. -/
  | bond (i : Fin 3)
  /-- Displacements at successive lattice spacings. -/
  | pair (ξ : ℕ → Site)

/-- A moving pair uses many lattice steps but has vanishing physical size. -/
def Probe.Fits (a : ℕ → Spacing) : Probe → Prop
  | .bond _ => True
  | .pair ξ =>
    Tendsto (fun k => radius (displacement (ξ k))) atTop atTop ∧
    Tendsto (fun k => (a k).val * radius (displacement (ξ k))) atTop (𝓝 0)

/-- The endpoints of a probe differ by this vector at step k. -/
def Probe.offset (k : ℕ) : Probe → Site
  | .bond i => Pi.single i 1
  | .pair ξ => ξ k

/-- The target polarization changes with the direction of the lattice pair. -/
def Probe.polarization (k : ℕ) (c : Probe) : Point 2 :=
  let v := displacement (c.offset k)
  (radius v)⁻¹ • v

/-- Current in physical units, with no additional magnetic factor. -/
def Probe.value (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing) (k : ℕ)
    (c : Probe) (x : Site) (σ : SpinConfiguration 2) : ℝ :=
  a.val⁻¹ ^ 2 * match c with
    | .bond i => Current.bond betaChi i x σ
    | .pair ξ => PointSplitting.pair ν (ξ k) x σ

/-- The real spin basis together with probe choices for current insertions. -/
abbrev Slot : Type := Fin 2 ⊕ Probe

/-- Read a mixed product in the same spin configuration. -/
def observable (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (k : ℕ) : LatticeObservable Slot
  | a, .inl i, p, σ => spinValue z a (Pi.single i 1) p σ
  | a, .inr c, p, σ => c.value ν a k p σ

/-- Each slot is assigned the nearest spin or the nearest bond or pair
midpoint. Index the latter by its starting site. -/
def site (a : Spacing) (k : ℕ) (l : Slot) (x : Point 2) : Site :=
  let v := Sum.elim (fun _ => (0 : Point 2)) (displacement ∘ Probe.offset k) l
  fun i => round (x i / a.val - v i / 2)

/-- Polarized Euclidean labels corresponding to the actual lattice slots. -/
def label (k : ℕ) : Slot → Label
  | .inl i => spin i
  | .inr c => .inr ((), c.polarization k)

/-- Uniform convergence of every fixed position difference on separated
compact sets, with the entire lattice pair translated in each difference. -/
def HasMixedLimit (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (G : Mixed) : Prop :=
  ∀ a : ℕ → Spacing, Vanishing a → ∀ n (l : Fin n → Slot),
    (∀ i c, l i = .inr c → c.Fits a) →
    ∀ (D : List (Fin n × Fin 3)) (A : Set (Config 2 n)),
      IsCompact A → (∀ x ∈ A, Function.Injective x) →
        TendstoUniformlyOn (fun k x =>
          forwardDifferences (d := 2) (a k).val D
            (latticeCorrelation ν (observable ν z k) (a k) l)
            (fun i => site (a k) k (l i) (x i)) -
          partialDerivatives D (G n (label k ∘ l)) x) (fun _ => 0) atTop A

/-- A single undifferentiated current on the full space of positions,
with Lebesgue measure also in the location of the current. -/
def density (G : Mixed) {m : ℕ} (l : Fin m → Fin 2) (v : Point 2) :
    Config 2 (m + 1) → ℝ :=
  G (m + 1) (Fin.cons (.inr ((), v)) (spin ∘ l))

/-- The spin pair at p−hv and p+hv, in this order. Its determinant has
the positive coefficient of S21 (4). Each magnetic field has unit covariance. -/
def continuumPair (K : Kernel 2) (Δ B : ℝ) {m : ℕ} (l : Fin m → Fin 2)
    (v : Point 2) (h : Spacing) (x : Config 2 (m + 1)) : ℝ :=
  spinPairKernel K Δ B ![v] ![h] l (Fin.append ![x 0] (Fin.tail x))

/-- Local convergence of the densities in L^(12/11), including all
coincidences. The comparison density may have a varying polarization. -/
def StrongLimit {n : ℕ} (F H : ℕ → Config 2 n → ℝ) : Prop :=
  ∀ A : Set (Config 2 n), IsCompact A →
    let μ := volume.restrict A
    (∀ᶠ k in atTop, MemLp (F k) (12 / 11) μ ∧ MemLp (H k) (12 / 11) μ) ∧
    Tendsto (fun k => eLpNorm (F k - H k) (12 / 11) μ) atTop (𝓝 0)

/-- S21 (1), (5), (6). One positive bond, a moving lattice pair and a
continuum pair all recover this same current on overlapping magnetic
windows. The local norm is applied to cell densities, never to atomic sums. -/
structure HasStrongLimit (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (K : Kernel 2) (Δ B : ℝ) (G : Mixed) : Prop where
  lattice : ∀ a : ℕ → Spacing, Vanishing a → ∀ c : Probe, c.Fits a →
    ∀ m (l : Fin m → Fin 2),
      let slots : Fin (m + 1) → Slot := Fin.cons (.inr c) (.inl ∘ l)
      StrongLimit (fun k x => latticeCorrelation ν (observable ν z k) (a k) slots
        (fun i => site (a k) k (slots i) (x i)))
        (fun k => density G l (c.polarization k))
  continuum : ∀ m (l : Fin m → Fin 2) (v : Point 2), radius v = 1 →
    ∀ h : ℕ → Spacing, Tendsto h atTop atBot →
      StrongLimit (fun k => continuumPair K Δ B l v (h k)) (fun _ => density G l v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting
end
