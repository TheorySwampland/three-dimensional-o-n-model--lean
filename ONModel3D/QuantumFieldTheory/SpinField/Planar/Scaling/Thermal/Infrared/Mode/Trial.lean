module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mirror.Power

/-! Finite two-row measurements for a collapsing dipole. The second
source is the same magnetic probe at the reference scale. All entries
in each minor use one unresampled spin law and one mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode

open Critical Filter
open scoped Topology

def radius (j : ℕ) (s : ℝ) := ((2:ℝ)^j)⁻¹ * s

def power (e : ℝ) (k : ℕ) := ((2:ℝ)^k)^e

theorem power_pos (e : ℝ) (k : ℕ) : 0 < power e k := by unfold power; positivity

theorem radius_pos {s : ℝ} (j : ℕ) (hs : 0 < s) : 0 < radius j s := by
  unfold radius
  positivity

theorem mul_radius (j k : ℕ) (s : ℝ) :
    2^k * radius (j+k) s = radius j s := by
  unfold radius
  rw [pow_add]
  field_simp

theorem radius_large {S : ℕ → ℝ} (hS : Tendsto S atTop atTop) (j : ℕ) :
    Tendsto (fun i => radius j (S i)) atTop atTop :=
  hS.const_mul_atTop (by positivity : 0 < ((2:ℝ)^j)⁻¹)

/-- One entry in a real matrix of lattice covariances. -/
def entry (R : Row) (G : ℝ → ℝ) (H : Dipole) (r : ℝ) (Y : Observable) : ℝ :=
  pairing R.state (R.probe G H r) Y

theorem entry_test (R : Row) (G : ℝ → ℝ) (H A : Dipole) (r x : ℝ) :
    entry R G H r (R.test G A x) = covariance R.field G H A r x :=
  integral_inner_outer ..

/-- The two radii in the inner slot are r and y. The outer slots
are a dipole at x and either its double, its clipping or a wall reading. -/
def Minor (R : Row) (G : ℝ → ℝ) (H A : Dipole) (e γ B r y : ℝ) (k : ℕ) : Prop :=
  let x := 2^k*y
  ∀ Y : Observable, (Y = R.test G A (2*x) ∨ angle R x Y ∨
      ∃ T > (0:ℝ), Y = clipped T (R.test G A x)) →
    |power e k * entry R G H y (R.test G A x) * entry R G H r Y -
      power e k * entry R G H y Y * entry R G H r (R.test G A x)| ≤
        B * power (-(e+2*γ)) k * R.cost G H r y

/-- The k-th comparison is tested before taking either limit.
The exponent in the minor leaves a gap above the allowed wall growth.
No choice of amplitudes for the shrinking insertions enters this test. -/
def Rank (L : ℕ → Row) (P : FieldLaw 2) (G : ℝ → ℝ) (E : FieldLaw 2 → ℝ)
    (H A : Dipole) (γ : ℝ) : Prop :=
  ∀ Q ∈ cluster P G, ∀ r S : ℕ → ℝ, Tendsto S atTop atTop →
    HasFieldLimit atTop (zoom P G ∘ S) Q → (∀ i, 1 ≤ r i) →
    Tendsto (fun i => r i / S i) atTop (𝓝 0) →
    ∀ j : ℕ, ∃ B > (0:ℝ), ∀ᶠ k in atTop, ∀ᶠ i in atTop, ∀ᶠ a in atTop,
      Minor (L a) G H A (E Q) γ B (r i) (radius (j+k) (S i)) k

/-- Fixed-ratio data on the reference row, normalized at its own
magnetic energy. The positive leading coefficient is denoted by a. -/
structure Reference (R : Row) (G : ℝ → ℝ) (H A : Dipole)
    (e a B T y : ℝ) (k : ℕ) (ε : ℝ) : Prop where
  main : |power e k * covariance R.field G H A y (2^k*y) - a| ≤ ε
  next : |power e k * covariance R.field G H A y (2*(2^k*y)) - (2:ℝ)^(-e)*a| ≤ ε
  bounded : ∀ Y : Observable, angle R (2^k*y) Y →
    |power e k * entry R G H y Y| ≤ B
  clip : |power e k * entry R G H y (tail R G A (2^k*y) T)| ≤ a/4

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode
end
