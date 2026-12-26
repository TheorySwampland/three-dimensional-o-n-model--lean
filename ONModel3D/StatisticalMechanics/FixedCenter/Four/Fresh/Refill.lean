module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fresh.Reading
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fresh.Projection
import Mathlib.Tactic

/-! The same positive readings and moment estimates hold inside or outside the marked region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fresh

open MeasureTheory Finset
open Four.Stream
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph N V E} {m : ℕ} {Δ C K R : ℝ} {t : E → ℝ}


variable (G) (hC : 1 ≤ C) (hκ : 1/2 ≤ Clip.κ m Δ R) (I : Finset E)

include hC hκ

omit [DecidableEq E] in
theorem refill_spin (i : V) :
    Reading (Fill.refill G m Δ C R I) (fun y => G.A y.1.1 i true) (cost N G.β) := by
  have h := spin_preserving G hC hκ I i
  exact spin_reading G h.measurable h.map_eq.le

theorem refill_center (e : E) :
    Reading (Fill.refill G m Δ C R I) (fun y => y.1.2 (e,true)) (cost N G.β) :=
  center_reading N G.pos ((measurable_pi_apply _).comp measurable_fst.snd) (center_le G hC hκ I e)

omit [DecidableEq E] in
theorem refill_spin_pos (i : V) :
    ∀ᵐ y ∂Fill.refill G m Δ C R I, 0 < ‖G.A y.1.1 i true‖ :=
  (refill_spin G hC hκ I i).pos

theorem refill_center_pos (e : E) :
    ∀ᵐ y ∂Fill.refill G m Δ C R I, 0 < ‖y.1.2 (e,true)‖ :=
  (refill_center G hC hκ I e).pos

omit [DecidableEq E] in
theorem refill_spin_log (i : V) :
    Integrable (fun y => Real.log ‖G.A y.1.1 i true‖ ^ 4) (Fill.refill G m Δ C R I) ∧
      (∫ y, Real.log ‖G.A y.1.1 i true‖ ^ 4 ∂Fill.refill G m Δ C R I) ≤ cost N G.β :=
  (refill_spin G hC hκ I i).log

theorem refill_center_log (e : E) :
    Integrable (fun y => Real.log ‖y.1.2 (e,true)‖ ^ 4) (Fill.refill G m Δ C R I) ∧
      (∫ y, Real.log ‖y.1.2 (e,true)‖ ^ 4 ∂Fill.refill G m Δ C R I) ≤ cost N G.β :=
  (refill_center G hC hκ I e).log

theorem refill_positive :
    ∀ᵐ y ∂Fill.refill G m Δ C R I, (∀ i, 0 < ‖G.A y.1.1 i true‖) ∧
      (∀ e, 0 < ‖y.1.2 (e,true)‖) :=
  (ae_all_iff.mpr (refill_spin_pos G hC hκ I)).and (ae_all_iff.mpr (refill_center_pos G hC hκ I))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fresh
end
