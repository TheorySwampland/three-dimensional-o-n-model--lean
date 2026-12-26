module

public import ONModel3D.StatisticalMechanics.Susceptibility.Leg.Gradient

/-! Expand the site weights while retaining the edge weights. Every resulting
Fourier coefficient is nonnegative, so one can keep only the two opposite
field arrows at the marked points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Leg

open Finset PhaseDiagram
open XY.Current (Arrow complexTest direction generating insertion monomial)

variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D]

theorem insertion_mul (F : C(V → Circle, ℂ)) (p : XY.Charge V) :
    insertion 1 (F * complexTest p) = insertion p F := by
  rw [XY.Current.insertion_apply, XY.Current.insertion_apply]
  simp [mul_comm (F _)]

theorem product_series (F : C(V → Circle, ℂ)) (q : D → XY.Charge V) (B : D → ℝ) :
    HasSum (fun m => XY.Current.weight B m * insertion (monomial q m) F)
      (insertion 1 (F * generating q B)) := by
  let L := (insertion (1 : XY.Charge V)).comp
    (ContinuousLinearMap.mul ℝ C(V → Circle, ℂ) F)
  have h := L.hasSum (XY.Current.generating_series q B)
  refine h.congr_fun fun m => ?_
  rw [map_smul, smul_eq_mul]
  exact congrArg (_ * ·) (insertion_mul F _).symm

theorem keep {A : E → ℝ} {B : D → ℝ} (q : E → XY.Charge V) (r : D → XY.Charge V)
    (hA : ∀ e, 0 ≤ A e) (hB : ∀ i, 0 ≤ B i) (m : D → ℕ) :
    XY.Current.weight B m * insertion (monomial r m) (generating q A) ≤
      insertion 1 (generating q A * generating r B) := by
  refine le_hasSum (product_series (generating q A) r B) m fun n _ =>
    mul_nonneg (XY.Current.weight_nonneg hB n) ?_
  exact (XY.Current.hasSum_sector q A _).nonneg (XY.Current.sector_nonneg q hA _)

variable [DecidableEq V]

/-- The two arrow labels are distinct even when the sites coincide. -/
def ends (x y : V) : Arrow V → ℕ := Pi.single (x,true) 1 + Pi.single (y,false) 1

omit [Fintype V] [DecidableEq V] in
theorem ends_distinct (x y : V) : (x,true) ≠ (y,false) := by simp

theorem weight_ends (B : V → ℝ) (x y : V) :
    XY.Current.weight (XY.Current.rate B) (ends x y) = B x / 2 * (B y / 2) := by
  have h := ends_distinct x y
  rw [XY.Current.weight, prod_eq_mul_of_mem (x,true) (y,false) (mem_univ _) (mem_univ _) h]
  · simp [ends, XY.Current.rate]
  · intro a _ ha
    simp [ends, Pi.single_eq_of_ne ha.1, Pi.single_eq_of_ne ha.2]

theorem monomial_ends (x y : V) :
    monomial (direction XY.evaluation) (ends x y) = pair x y := by
  rw [ends, XY.Current.monomial_mul, XY.Current.monomial_single, XY.Current.monomial_single,
    pow_one, pow_one, pair, div_eq_mul_inv]
  rfl

/-- The two field legs have coefficient one half per leg. -/
theorem keep_ends {A : E → ℝ} {B : V → ℝ} (q : E → XY.Charge V)
    (hA : ∀ e, 0 ≤ A e) (hB : ∀ i, 0 ≤ B i) (x y : V) :
    B x / 2 * (B y / 2) * insertion (pair x y) (generating q A) ≤
      insertion 1 (generating q A * generating (direction XY.evaluation) (XY.Current.rate B)) := by
  have h := keep q (direction XY.evaluation) hA (XY.Current.rate_nonneg hB) (ends x y)
  rwa [weight_ends, monomial_ends] at h

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Leg
end
