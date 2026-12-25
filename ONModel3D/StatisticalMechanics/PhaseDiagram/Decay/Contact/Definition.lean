module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Label
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Allowed

/-! Quantities of a spin law for one nonnegative window, summable/contact.md.
The law is either the Gibbs law of a finite ferromagnetic graph or an
infinite-volume state, and windows are read on a finite set of sites. The masses
of the prescribed pairings of plateau/tilted.md are read from the spins through
`core`, whose expansion in the amplitude `a` has nonnegative coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate

variable {I : Type*} {N : ℕ+}

/-- The real part of a mean. -/
def corr (μ : Measure (I → Spin N)) (F : (I → Spin N) → ℂ) : ℝ := (∫ σ, F σ ∂μ).re

/-- The smeared coordinate `z f`. -/
def wave (i j : Fin N) (S : Finset I) (f : I → ℝ) (σ : I → Spin N) : ℂ :=
  ∑ x ∈ S, (f x : ℂ) * coord i j (σ x)

/-- The smeared component `s f`. -/
def part (i : Fin N) (S : Finset I) (f : I → ℝ) (σ : I → Spin N) : ℝ :=
  ∑ x ∈ S, f x * (σ x).val i

/-- The propagator `G x y`. -/
def kernel (μ : Measure (I → Spin N)) (i j : Fin N) (x y : I) : ℝ :=
  corr μ fun σ => coord i j (σ x) * conj (coord i j (σ y))

section Window

variable (μ : Measure (I → Spin N)) (i j : Fin N) (S : Finset I) (f : I → ℝ)

/-- The variance `V` of the window. -/
def level : ℝ := corr μ fun σ => wave i j S f σ * conj (wave i j S f σ)

/-- The fourth-order deficit `D`, not normalized by the variance. -/
def deficit : ℝ := level μ i j S f ^ 2 -
  corr μ (fun σ => wave i j S f σ ^ 2 * conj (wave i j S f σ) ^ 2) / 2

/-- The response `w x` of a site to the window. -/
def reach (x : I) : ℝ := corr μ fun σ => coord i j (σ x) * conj (wave i j S f σ)

/-- The loss `E x` of the response in the presence of one bridge. -/
def loss (x : I) : ℝ := level μ i j S f * reach μ i j S f x -
  corr μ (fun σ => coord i j (σ x) * wave i j S f σ * conj (wave i j S f σ) ^ 2) / 2

/-- The fourth charge contact `A` on the sites of `B`. -/
def touch (B : Finset I) : ℝ := ∑ x ∈ B,
  corr μ (fun σ => coord i j (σ x) ^ 4 * conj (wave i j S f σ) ^ 4) / 24

/-- The error `L` of the signal. -/
def leak (B : Finset I) : ℝ := ∑ x ∈ B, reach μ i j S f x ^ 3 * loss μ i j S f x

/-- The partition function `P t` in the field `t * sqrt 2` along the window. -/
def tiltMass (t : ℝ) : ℝ := ∫ σ, Real.exp (t * √2 * part i S f σ) ∂μ

/-- The transverse two-point function `K x y` in the field. -/
def lateral (t : ℝ) (x y : I) : ℝ :=
  2 * (∫ σ, (σ x).val j * (σ y).val j * Real.exp (t * √2 * part i S f σ) ∂μ) / tiltMass μ i S f t

end Window

/-- The amplitude `b` of the second axis, `a ^ 2 + b ^ 2 = t ^ 2`. -/
def slope (a t : ℝ) : ℂ :=
  if a ≤ t then (√(t ^ 2 - a ^ 2) : ℂ) else Complex.I * (√(a ^ 2 - t ^ 2) : ℂ)

/-- The source `sqrt 2 * (a * s f 1 + b * s f 3)` of plateau/tilted.md. -/
def source (i k : Fin N) (S : Finset I) (f : I → ℝ) (a t : ℝ) (σ : I → Spin N) : ℂ :=
  (√2 : ℂ) * (a * part i S f σ + slope a t * part k S f σ)

/-- The mean of `z x ^ m * conj (z y) ^ m` in the source of amplitude `a`. Its expansion
is `∑ r, c r * a ^ (2 * r) * B m r` with the masses `B m r` and constants `c r > 0`. -/
def core (μ : Measure (I → Spin N)) (i j k : Fin N) (S : Finset I) (f : I → ℝ) (m : ℕ)
    (a t : ℝ) (x y : I) : ℝ :=
  corr μ (fun σ => coord i j (σ x) ^ m * conj (coord i j (σ y)) ^ m *
    Complex.exp (source i k S f a t σ)) / tiltMass μ i S f t

/-- The Gibbs law of a finite graph with action `H`. -/
def gibbs [Fintype I] (H : (I → Spin N) → ℝ) : Measure (I → Spin N) :=
  (LeeYang.prior I N).tilted H

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact
end
