module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Account.Valid
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Site.Bound

/-! The lift of the projected table has the same readable coordinates
as the original spins. Evaluate both paid terms on this common record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Account

open MeasureTheory LeeYang PhaseDiagram Moderate Moderate.Sweep Scan Trial
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped Classical

variable {N : ℕ+} {k R m : ℕ}
local notation "T" => DyadicTorus k

namespace Setup
variable (B : Setup N k R m)

variable (ω : Tape (DyadicTorus k) (R+1)) (i : Slot (DyadicTorus k) (R+1))

theorem outer_stop (σ : Vertex T → Spin N) :
    outer B.a B.b σ ∈ B.stop ω i ↔ accept B.hab B.H B.P ω σ i :=
  (B.agree ω i ω σ (lift B.hab (outer B.a B.b σ)) (fun _ _ => rfl)
    (fun v _ => (spinProj_lift_outer B.hab σ v).symm)).1

theorem outer_read (σ : Vertex T → Spin N) (f : (Vertex T → Spin N) → ℝ) :
    B.observe ω i f (lift B.hab (outer B.a B.b σ)) = B.observe ω i f σ :=
  Site.lift_look B.hab (adapted_pre B.hab B.H B.P ω i) _ _ _

theorem center_point (σ : Vertex T → Spin N) :
    B.test.center ω i (outer B.a B.b σ) ^ 2 * B.x ω i σ ≤
      2 * Stage.cross B.hab B.H B.P (stage i) B.c (B.P.site i) ω σ := by
  have hx := ((B.observation (stage i)).point (B.P.site i) ω σ).1
  rw [← B.x_eq] at hx
  rw [Stage.cross, Precise.entrance, Plan.atSite_site, ← B.x_eq]
  by_cases hs : accept B.hab B.H B.P ω σ i
  · have he := ((accept_iff B.hab B.H B.P ω σ i).mp hs).1
    rw [ite_eq_left he, one_mul]
    simp only [test, Set.indicator_of_mem ((B.outer_stop ω i σ).mpr hs), d, x, B.outer_read]
    refine (mul_le_mul_of_nonneg_right (B.ratio_sq ω i σ) hx).trans_eq ?_
    rw [mul_right_comm, mul_assoc]
    rfl
  · simp only [test, Set.indicator_of_notMem (mt (B.outer_stop ω i σ).mp hs),
      zero_pow (by norm_num : 2 ≠ 0), zero_mul]
    refine mul_nonneg zero_le_two (mul_nonneg ?_ (mul_nonneg hx (B.factor ω i σ).1))
    split <;> norm_num

theorem jump_point (σ : Vertex T → Spin N) :
    B.test.jumpCost ω i (outer B.a B.b σ) ≤
      Stage.penalty B.hab B.H B.P (stage i) (B.P.site i) ω σ := by
  rw [Stage.penalty, Plan.atSite_site, ← B.x_eq, ← B.A_eq]
  by_cases hs : accept B.hab B.H B.P ω σ i
  · simp only [Test.jumpCost, test, Set.indicator_of_mem ((B.outer_stop ω i σ).mpr hs),
      ite_eq_left hs, x, A, B.outer_read]
    exact le_add_of_nonneg_left zero_le_one
  · simp only [Test.jumpCost, test, Set.indicator_of_notMem (mt (B.outer_stop ω i σ).mp hs),
      ite_eq_right hs, le_refl]

end Setup

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Account
end
