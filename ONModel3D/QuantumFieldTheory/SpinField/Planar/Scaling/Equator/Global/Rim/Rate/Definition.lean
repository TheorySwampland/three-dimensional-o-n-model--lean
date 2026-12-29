module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Real estimates for a horizontal test in a square with two buffers.
The arguments of `F` are the half-width of the square, the half-width
of the test and its height. One expansion keeps the test fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate

open Filter
open scoped Topology

variable (F : ℝ → ℝ → ℝ → ℝ)

/-- Monotonicity as the test grows within a fixed square. -/
def Ordered : Prop :=
  ∀ r w w' h h' : ℝ, 0 < r → 0 < w → w ≤ w' → w' ≤ r → 0 < h →
    h ≤ h' → h' ≤ r → F r w h ≤ F r w' h'

/-- A bound for one enlargement, keeping both ways to pay for the small tip. -/
def Expansion (κ c C D q₀ : ℝ) : Prop :=
  ∀ r w q A : ℝ, 0 < r → 0 < w → w ≤ κ*r → 0 < q → q ≤ q₀ → 0 ≤ A →
    (∀ u : ℝ, 0 < u → u ≤ r → F u (u/8) (q₀*u) ≤ A) →
    F r w (q*r) ≤ F (2*r) w (q*r) +
      4 * min (F (c*r) (c*r/8) (2*q^2*r)) (D*q^4*r^2) +
      C*q*(1+|Real.log q|)*(D+A)

/-- The coefficient of the unknown cost is fixed before choosing the cutoff. -/
def Rule (κ : ℝ) : Prop :=
  ∃ c C δ : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 ≤ C ∧ 0 < δ ∧
    ∀ q₀ : ℝ, 0 < q₀ → q₀ ≤ δ → ∃ D : ℝ, 0 ≤ D ∧ Expansion F κ c C D q₀

/-- A provisional growing bound. Its coefficient may depend on the model. -/
def Start (q₀ : ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ r q : ℝ, 0 < r → 0 < q → q ≤ q₀ →
    F r (r/8) (q*r) ≤ M*(1+r)^(1/5:ℝ)*q^(1/4:ℝ)

/-- The logarithmic estimate supplied by the straight strip. -/
def LogBound : Prop :=
  ∃ D δ : ℝ, 0 ≤ D ∧ 0 < δ ∧ ∀ r q : ℝ, 0 < r → 0 < q → q ≤ δ →
    F r (r/8) (q*r) ≤ D*(1+Real.log (2+r))*Real.sqrt q

/-- A fixed relative opening can be cut into two smaller openings. -/
def Seam (q₀ : ℝ) : Prop :=
  ∃ ρ D : ℝ, 0 < ρ ∧ 2*ρ^(1/16:ℝ) < 1 ∧ 0 ≤ D ∧
    (∀ r : ℝ, 0 < r → r ≤ 1 → F r (r/8) (q₀*r) ≤ D) ∧
    ∀ r : ℝ, 0 < r →
      F r (r/8) (q₀*r) ≤ D + 2*F (ρ*r) (ρ*r/8) (q₀*(ρ*r))

/-- The two buffers eventually fill the plane around a fixed test. -/
def Vanish : Prop :=
  ∀ r h : ℝ, 0 < r → 0 < h → Tendsto (fun L : ℝ => F L (r/8) h) atTop (𝓝 0)

/-- The uniform first estimate at a fixed relative width. -/
def Quarter (κ q₀ B : ℝ) : Prop :=
  ∀ r q : ℝ, 0 < r → 0 < q → q ≤ q₀ → F r (κ*r) (q*r) ≤ B*q^(1/4:ℝ)

/-- The estimate after the two refinements. -/
def Sharp (κ q₀ K : ℝ) : Prop :=
  ∀ r q : ℝ, 0 < r → 0 < q → q ≤ q₀ →
    F r (κ*r) (q*r) ≤ K*q*(1+|Real.log q|)

/-- Every exponent below one is allowed at this width. -/
def Power (κ ν : ℝ) : Prop :=
  ∃ q₀ K : ℝ, 0 < q₀ ∧ 0 ≤ K ∧ ∀ r h : ℝ, 0 < r → 0 < h → h ≤ q₀*r →
    F r (κ*r) h ≤ K*(h/r)^ν

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate
end
