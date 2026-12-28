module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The four-point test at the self-dual cross ratio. The integer rows
act on the singlet, odd and charge-two channels, in that order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open Finset

/-- Internal channels of the two dipoles and the equal-charge pair. -/
inductive Sector where
  | singlet
  | odd
  | charged
  deriving DecidableEq

/-- Spin parity from interchanging the two inner points. -/
def Sector.parity (g : Sector) : ℕ := if g = .odd then 1 else 0

/-- A mixed derivative together with the three signs of a crossing relation. -/
structure Row where
  a : ℕ
  b : ℕ
  s : ℤ
  o : ℤ
  t : ℤ
  deriving DecidableEq

def Row.sign (r : Row) : Sector → ℤ
  | .singlet => r.s
  | .odd => r.o
  | .charged => r.t

/-- At even order one tests the odd function. At odd order one tests
either of the two even functions. -/
def Row.Admissible (r : Row) : Prop :=
  r.b ≤ r.a ∧ r.a + r.b ≤ 11 ∧ r.s = 1 ∧
    (if (r.a + r.b) % 2 = 0 then r.o = -1 ∧ r.t = -1
     else (r.o = 1 ∧ r.t = 0) ∨ (r.o = -1 ∧ r.t = 1))

instance (r : Row) : Decidable r.Admissible := by unfold Row.Admissible; infer_instance

/-- Scaled derivatives of the logarithmic slope of the radial coordinate.
Only indices below eleven enter the test. -/
def slope (j : ℕ) : ℤ :=
  [1, -1, -1, 5, 17, -121, -721, 6845, 58337, -698161, -7734241].getD j 0

/-- The scaled derivative polynomial `Qₙ = 2ⁿ qₙ` for a single leg. -/
def jet (Δ X : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => -2 * Δ * jet Δ X n + Real.sqrt 2 * X *
      ∑ j ∈ range (n + 1), (n.choose j : ℝ) * (slope j : ℝ) * jet Δ X (n - j)
termination_by n => n
decreasing_by all_goals omega

/-- Legendre angular average in the Fourier basis. -/
def angular (l : ℕ) (f : ℝ → ℝ) : ℝ :=
  (4 ^ l : ℝ)⁻¹ * ∑ i ∈ range (l + 1),
    (i.centralBinom : ℝ) * ((l - i).centralBinom : ℝ) * f (l - 2 * (i : ℝ))

/-- The same positive factor `2^11` multiplies every mixed derivative.
The radial decay at the crossing point is absorbed into the spectral measure. -/
def block (r : Row) (Δ E : ℝ) (l : ℕ) : ℝ :=
  2 ^ (11 - (r.a + r.b)) *
    angular l (fun m => jet Δ (E + m) r.a * jet Δ (E - m) r.b)

/-- Value of the integer functional on a single energy and spin. -/
def combine (c : List (ℤ × Row)) (g : Sector) (Δ E : ℝ) (l : ℕ) : ℝ :=
  (c.map fun p => (p.1 : ℝ) * (p.2.sign g : ℝ) * block p.2 Δ E l).sum

/-- Magnetic dimension endpoint in twentieths. -/
def upper (i : Fin 5) : ℕ := 11 + i.val

/-- Singlet test threshold in twentieths. -/
def cut (i : Fin 5) : ℕ := if i.val = 4 then 55 else 40 + 4 * i.val

/-- Lower endpoint tested on a nonvacuum block. -/
def floorEnergy (d : ℕ) (g : Sector) (l : ℕ) : ℝ :=
  if l = 0 ∧ g = .singlet then (d : ℝ) / 20 else (l : ℝ) + 1

/-- Conditions on the finite functional. Uniformity in energy and spin
includes both unbounded tails. -/
structure Valid (c : List (ℤ × Row)) (hi d : ℕ) : Prop where
  admissible : ∀ p ∈ c, p.2.Admissible
  vacuum : ∀ Δ : ℝ, 1 / 2 ≤ Δ → Δ ≤ (hi : ℝ) / 20 →
    0 < combine c .singlet Δ 0 0
  nonneg : ∀ (g : Sector) (Δ E : ℝ) (l : ℕ), 1 / 2 ≤ Δ → Δ ≤ (hi : ℝ) / 20 →
    l % 2 = g.parity → floorEnergy d g l ≤ E → 0 ≤ combine c g Δ E l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
