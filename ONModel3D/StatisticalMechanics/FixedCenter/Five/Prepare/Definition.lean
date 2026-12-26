module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge.Exception
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain.Angular
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Budget.Edge
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage.Definition

/-! Fixed-data inputs to the preparation of the angular transport plan.
The exponent is fixed before choosing the field, radius and observation
scales in centerstep/rate.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Prepare

open MeasureTheory Set
open Transport (IsOptimal cost)
open Heat (truncated)
open Split (Box law plus minus)

def power : ℝ := 1.9999

theorem power_gt : 1 < power := by norm_num [power]

theorem power_lt : power < 2 := by norm_num [power]

/-- A fixed graph, its prescribed total radii, and the optimal split plan. -/
structure Input (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] where
  u : E → V
  v : E → V
  J : E → ℝ
  s₀ : E → ℝ
  d : V → ℝ
  D : ℝ
  t : ℝ
  b : ℝ
  h : ℝ
  k : ℝ
  K : ℕ
  X : ℝ
  π : Measure ((V → ℝ) × (V → ℝ))
  net : Network u v J D
  box : Box d
  pos : 0 < t
  small : t ≤ 1/2
  shift : ∀ e, |s₀ e| ≤ t
  lower : t ≤ b
  upper : b ≤ 1
  cut : 0 < h
  width : h ≤ b
  ge : 1 ≤ k
  price : k*h^2 ≤ 1
  face : b^2 ≤ k ^ (1-power)
  ratio : h ^ power ≤ k ^ (1-power)
  degree : D ^ 2 / 2 ≤ K
  opt : IsOptimal (law d (plus u v J s₀ d)) (law d (minus u v J s₀ d)) (cost (truncated h)) π
  nonneg : 0 ≤ X
  trial : (∫ z, cost (truncated h) z ∂π) ≤ h^2 * X

namespace Input

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (A : Input V E)

abbrev P := plus A.u A.v A.J A.s₀ A.d
abbrev Q := minus A.u A.v A.J A.s₀ A.d
abbrev μ := law A.d A.P
abbrev ν := law A.d A.Q
abbrev c := truncated A.h
abbrev radius := √A.t

def trialCost := ∫ z, cost A.c z ∂A.π

def budget := Charge.budget A.u A.v A.J A.s₀ A.d power A.radius A.k A.K

def sum := A.X + A.budget + A.radius * Fintype.card V

def total := Charge.poly A.K * A.sum

end Input

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Prepare
end
