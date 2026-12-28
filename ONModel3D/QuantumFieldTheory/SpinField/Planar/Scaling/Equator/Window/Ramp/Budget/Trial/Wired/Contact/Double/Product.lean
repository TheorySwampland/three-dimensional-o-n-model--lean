module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Definition

/-! First reaching the common negative vertex discharges one positive
label. The second response decreases under radial depletion, including
when both labels occupy the same site. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Double

open MeasureTheory NonGaussian.Bridge Thermal.Length.Arrival Thermal.Length.Weak
open Thermal.Ring.Patch (fixed)
open Chain.Signed (environment)
open scoped ENNReal

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (g : NonGaussian.Bridge.Graph V E) (S : Finset V) {t : ℝ}

theorem same (u v b : V) {q : V → ℝ} (hq : 0 ≤ q) :
    four g u v b b q ≤ response g q u b * response g q v b := by
  let A (i : V) := i = b
  let F (i : V) (r : V → ℝ) := ENNReal.ofReal (response g r i b)
  have hf (i) : Measurable (F i) := (continuous_response ..).measurable.ennreal_ofReal
  have hh : ENNReal.ofReal (response g q u b) = enter g q u A F :=
    (terminal_visit g hq u (show A b from rfl)).symm.trans (visit_self g hq)
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (response_nonneg ..) (response_nonneg ..))).mp
  rw [mul_comm, ENNReal.ofReal_mul (response_nonneg ..), hh, ← enter_mul g _ hf,
    ← four_rejoin g hq (show A b from rfl) (show A b from rfl)]
  refine enter_mono g hq ?_
  intro i hi r hr hu _
  change i = b at hi
  subst i
  unfold F
  rw [Exterior.at_center g hr, response_self g hr, response_comm g r,
    mul_comm (r b), ENNReal.ofReal_mul (response_nonneg ..)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (response_mono g hu _ _)) _

theorem product (u v : V) (ht : 0 ≤ t) {q : Option V → ℝ} (hq : 0 ≤ q)
    (ho : q none = 1) (hu : q (some u) = 1) (hv : q (some v) = 1)
    (hi : ∀ i ∈ S, q (some i) = 1) :
    four (ghost g S ht) (some u) (some v) none none q ≤
      fixed (environment g (q ∘ some)) u S * fixed (environment g (q ∘ some)) v S := by
  have hm (i : V) (hh : q (some i) = 1) :
      response (ghost g S ht) q (some i) none ≤ fixed (environment g (q ∘ some)) i S :=
    (response_at_entrance g S ht ho hh hi).trans_le (magnet_le_fixed _ S i ht)
  exact (same _ _ _ _ hq).trans (mul_le_mul (hm u hu) (hm v hv) (response_nonneg ..)
    ((response_nonneg ..).trans (hm u hu)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Double
