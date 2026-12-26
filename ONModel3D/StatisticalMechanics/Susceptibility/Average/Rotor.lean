module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Charge
public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Energy

/-! A finite angular graph and its conditional realization in a frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open PhaseDiagram
open FixedCenter.Large.Plane

/-- The conditional planar model. No lower bound on any coupling is required. -/
structure Rotor (V E : Type) where
  u : E → V
  v : E → V
  J : E → ℝ
  f : V → ℝ
  off : ∀ e, u e ≠ v e
  ferro : ∀ e, 0 ≤ J e
  field : ∀ x, 0 ≤ f x

namespace Rotor

variable {V E : Type} [Fintype V] [Fintype E] (R : Rotor V E)

def rate : E ⊕ V → ℝ := Sum.elim R.J R.f

omit [Fintype V] [Fintype E] in
theorem rate_nonneg (e : E ⊕ V) : 0 ≤ R.rate e := by
  cases e with
  | inl e => exact R.ferro e
  | inr x => exact R.field x

def read (p : XY.Charge V) : ℝ :=
  XY.fourier (charge R.u R.v) R.rate p

theorem read_nonneg (p : XY.Charge V) : 0 ≤ R.read p :=
  XY.fourier_nonneg _ R.rate_nonneg _

def moment (x : V) (k : ℕ) : ℝ := R.read (XY.evaluation x ^ k)

def mixed (x y : V) : ℝ := R.read (XY.evaluation x * XY.evaluation y)

def total : ℝ := ∑ x, R.f x * R.moment x 1

def second : ℝ := ∑ x, ∑ y, R.f x * R.f y * R.mixed x y

def loss : ℝ := R.total ^ 2 - R.second

/-- The ordinary and field interactions incident to a single site. -/
def Limited [DecidableEq V] (L : ℝ) : Prop :=
  ∀ x, (∑ e, if R.u e = x ∨ R.v e = x then R.J e else 0) + R.f x ≤ L

/-- The homogeneous right side with a free positive number at every site. -/
def price (t : V → ℝ) : ℝ :=
  ∑ x, (t x * R.moment x 3 + ((t x)^4)⁻¹ * R.moment x 4)

end Rotor

/-- Planar form of disorder/average.md (2). The free parameters can be chosen
after conditioning has been removed. -/
def Planar (L C : ℝ) : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E),
    R.Limited L → ∀ t : V → ℝ, (∀ x, 0 < t x) → R.loss ≤ C * R.price t

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) {f : V → ℝ}

/-- The radial conditioning of the distinguished plane. -/
def conditional (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (σ : V → Spin N) : Rotor V E where
  u := A.u
  v := A.v
  J := edgeCoupling A.i A.j A.u A.v A.J σ
  f := siteField A.i A.j f σ
  off := A.off
  ferro := edgeCoupling_nonneg A.ferro σ
  field := siteField_nonneg (fun x => (hf x).1) σ

omit [Fintype V] in
theorem conditional_limited (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (σ : V → Spin N) :
    (conditional A hf σ).Limited (6 * |D| + 1) := by
  intro x
  refine add_le_add (le_trans ?_ ((incident_bound A x).trans ?_)) ?_
  · refine Finset.sum_le_sum fun e _ => ?_
    change (if A.u e = x ∨ A.v e = x then A.J e * _ else 0) ≤ _
    split
    · exact mul_le_of_le_one_right (A.ferro _)
        ((mul_le_of_le_one_left (radius_nonneg _) (radius_le_one _)).trans (radius_le_one _))
    · exact le_rfl
  · exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
  · exact (mul_le_of_le_one_right (hf x).1 (radius_le_one _)).trans (hf x).2

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
