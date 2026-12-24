module

public import ONModel3D.StatisticalMechanics.LeeYang.Pressure
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Spin systems with one hidden sign, uniform-phase-diagram/center/sign.md,
lines 3–33. The coordinate `a` of every spin is coupled by a ferromagnet and
sees no field. The other coordinates are coupled by matrices of no larger
norm and may see concave one-site potentials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign

open LeeYang MeasureTheory
open scoped InnerProductSpace

/-- The space of the visible coordinates. -/
abbrev View {N : ℕ+} (a : Fin N) := EuclideanSpace ℝ {k : Fin N // k ≠ a}

/-- The projection of a spin to the visible coordinates. -/
def view {N : ℕ+} (a : Fin N) (s : Spin N) : View a := WithLp.toLp 2 fun k => s.val k.val

/-- A finite graph with visible matrix couplings, hidden ferromagnetic couplings
and concave visible potentials which are smooth near the closed unit ball. -/
structure Model (I E : Type) [Fintype I] [Fintype E] {N : ℕ+} (a : Fin N) where
  source : E → I
  target : E → I
  loopless : ∀ e, source e ≠ target e
  coupling : E → ℝ
  matrix : E → View a →L[ℝ] View a
  norm_matrix_le : ∀ e, ‖matrix e‖ ≤ coupling e
  potential : I → View a → ℝ
  domain : I → Set (View a)
  isOpen_domain : ∀ i, IsOpen (domain i)
  ball_subset : ∀ i, Metric.closedBall 0 1 ⊆ domain i
  smooth : ∀ i, ContDiffOn ℝ 2 (potential i) (domain i)
  concave : ∀ i, ConcaveOn ℝ (Metric.closedBall 0 1) (potential i)

namespace Model

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a : Fin N} (M : Model I E a)

/-- The exponent of the density. -/
def action (σ : I → Spin N) : ℝ :=
  ∑ e, (⟪view a (σ (M.source e)), M.matrix e (view a (σ (M.target e)))⟫_ℝ +
    M.coupling e * ((σ (M.source e)).val a * (σ (M.target e)).val a)) +
  ∑ i, M.potential i (view a (σ i))

/-- The total hidden coupling at one site. -/
def degree [DecidableEq I] (i : I) : ℝ :=
  ∑ e, if M.source e = i ∨ M.target e = i then M.coupling e else 0

end Model

variable {I : Type} [Fintype I] {N : ℕ+} {a : Fin N}

/-- Change the hidden signs at the sites where `ε` is negative. -/
def flip (a : Fin N) (ε : I → ℤˣ) (σ : I → Spin N) (i : I) : Spin N :=
  ⟨WithLp.toLp 2 fun k => if k = a then ((ε i : ℤ) : ℝ) * (σ i).val k else (σ i).val k, by
    have h : ∀ k, ‖if k = a then ((ε i : ℤ) : ℝ) * (σ i).val k else (σ i).val k‖ =
        ‖(σ i).val k‖ := fun k => by
      split_ifs
      · rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
      · rfl
    have hs := norm_eq_of_mem_sphere (σ i)
    rw [EuclideanSpace.norm_eq] at hs
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simpa only [h] using hs⟩

/-- The conditional hidden two-point function, given all visible coordinates. -/
def pair (a : Fin N) [DecidableEq I] (H : (I → Spin N) → ℝ) (i j : I) (σ : I → Spin N) : ℝ :=
  (∑ ε : I → ℤˣ, (flip a ε σ i).val a * (flip a ε σ j).val a * Real.exp (H (flip a ε σ))) /
    ∑ ε : I → ℤˣ, Real.exp (H (flip a ε σ))

/-- The derivative of a visible function in the coordinates of one site. -/
def slope [DecidableEq I] (F : (I → View a) → ℝ) (i : I) (z : I → View a) : View a →L[ℝ] ℝ :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.single ℝ (fun _ => View a) i)

/-- The squared length of the gradient on the unit sphere of the spin at one site.
The ambient gradient has no component along the hidden axis, and its radial part
is removed. -/
def sphereSq [DecidableEq I] (F : (I → View a) → ℝ) (i : I) (z : I → View a) : ℝ :=
  ‖slope F i z‖^2 - (slope F i z (z i))^2

/-- A real function which is smooth near the product of the closed unit balls. -/
def IsSmooth (F : (I → View a) → ℝ) : Prop :=
  ∃ O : Set (I → View a), IsOpen O ∧ {z | ∀ i, ‖z i‖ ≤ 1} ⊆ O ∧ ContDiffOn ℝ 1 F O

/-- The visible coordinates of a configuration. -/
def views (a : Fin N) (σ : I → Spin N) (i : I) : View a := view a (σ i)

/-- Equation (1) of center/sign.md: the variance of a function of the visible
coordinates at the sites of `S` is bounded by the conditional hidden pairs. -/
def PairBound {E : Type} [Fintype E] [DecidableEq I] (M : Model I E a) : Prop :=
  ∀ (S : Finset I) (F : (I → View a) → ℝ), IsSmooth F →
    (∀ z w : I → View a, (∀ i ∈ S, z i = w i) → F z = F w) →
    ∀ r : I → ℝ, (∀ i ∈ S, 0 < r i) →
      covariance M.action (fun σ => F (views a σ)) (fun σ => F (views a σ)) ≤
        ∑ i ∈ S, ∑ j ∈ S, r j / r i *
          mean M.action (fun σ => pair a M.action i j σ * ‖slope F i (views a σ)‖^2)

/-- Equation (2) of center/sign.md, with the gradient on the unit spheres. The number
`D` bounds the total coupling at every site. -/
def SphereBound {E : Type} [Fintype E] [DecidableEq I] (M : Model I E a) : Prop :=
  ∀ (S : Finset I) (F : (I → View a) → ℝ), IsSmooth F →
    (∀ z w : I → View a, (∀ i ∈ S, z i = w i) → F z = F w) →
    ∀ D : ℝ, (∀ i, M.degree i ≤ D) →
      covariance M.action (fun σ => F (views a σ)) (fun σ => F (views a σ)) ≤
        max 1 D * S.card * ∑ i ∈ S, mean M.action (fun σ => sphereSq F i (views a σ))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign
end
