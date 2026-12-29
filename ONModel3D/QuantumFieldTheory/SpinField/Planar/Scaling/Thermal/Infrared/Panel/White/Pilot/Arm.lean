module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Arm.Origin
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Probe.Arm
import ONModel3D.StatisticalMechanics.Specification
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The expectation of a normalized trial reading against the actual
finite-window update is bounded uniformly in the outer spins.
The larger-radius estimate retains the ratio of magnetic legs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot

open MeasureTheory StatisticalMechanics PhaseDiagram Finset
open Thermal.Dose (arm arm_antitone arm_translate)
open Equator.Window
open Equator.Window.Ramp.Budget
open Equator.Window.Ramp.Budget.Trial
open Prediction (siteTest gap_le gap_self)

private theorem mean_le (b : Length.Band) (o : Site) (l t r : ℕ)
    (h : l + r ≤ t) (a : ℝ) (ha : 0 ≤ a) (σ : SpinConfiguration 2) (i : Fin 2) :
    |∫ τ, Relay.reading (Relay.offset o l) a τ i
      ∂(updateLaw b (move o (box t)) σ).toMeasure| ≤ a * arm b (box r) 0 := by
  let F := Relay.offset o l
  let D := move o (box t)
  let μ := (updateLaw (N := 2) b D σ).toMeasure
  have hb := (Length.in_band b.property).1.le
  have hi (x : Site) : Integrable (fun τ : SpinConfiguration 2 => (τ x).val i) μ :=
    (siteTest x i).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hx (x : Site) (hu : x ∈ F) :
      |∫ τ : SpinConfiguration 2, (τ x).val i ∂μ| ≤ arm b (box r) 0 := by
    have hz : move x (box r) ⊆ D := Prediction.move_inside
      ((Nat.add_le_add_right (gap_le.mpr (Relay.offset_subset o l hu)) r).trans h)
    have hc : x ∈ move x (box r) := gap_le.mp ((gap_self _).le.trans (Nat.zero_le _))
    change |∫ τ, siteTest x i τ ∂(updateLaw b D σ).toMeasure| ≤ _
    rw [integral_updateLaw]
    exact (Probe.site_bound hb (hz hc) i σ).trans
      ((arm_antitone hb hz hc).trans_eq (arm_translate _ _ _))
  have hc : 0 < (F.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (Relay.offset_nonempty o l))
  simp_rw [Relay.reading_apply]
  rw [integral_const_mul, integral_finsetSum _ (fun x _ => hi x), abs_mul,
    abs_of_nonneg (div_nonneg ha hc.le)]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans (sum_le_sum hx))
    (div_nonneg ha hc.le)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc,div_mul_cancel₀ _ hc.ne']

theorem arm_ratio (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (b : Length.Band) (o : Site) (l t : ℕ), 1 ≤ l → 2*l ≤ t →
      (t:ℝ)*m b ≤ 1 → ∀ (σ : SpinConfiguration 2) (i : Fin 2),
        |∫ τ, Relay.reading (Relay.offset o l) (1 / Plan.Scale.leg (XY.freeState b) l) τ i
          ∂(updateLaw b (move o (box t)) σ).toMeasure| ≤
        C * Plan.Scale.leg (XY.freeState b) t / Plan.Scale.leg (XY.freeState b) l := by
  obtain ⟨C,hC,h⟩ := arm_radius ht
  refine ⟨C,hC,fun b o l t hl hlt hm σ i => ?_⟩
  have hp := Probe.leg_pos (Length.Return.Active.band b) l
  refine (mean_le b o l t (t/2) (by omega)
    (1 / Plan.Scale.leg (XY.freeState b) l) (by positivity) σ i).trans ?_
  rw [div_mul_eq_mul_div,one_mul]
  exact div_le_div_of_nonneg_right (h b _ _ (by omega) (by omega) (by omega) hm) hp.le

theorem arm (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (b : Length.Band) (o : Site) (l : ℕ), 1 ≤ l →
      (l:ℝ)*m b ≤ 1 → ∀ (σ : SpinConfiguration 2) (i : Fin 2),
        |∫ τ, Relay.reading (Relay.offset o l) (1 / Plan.Scale.leg (XY.freeState b) l) τ i
          ∂(updateLaw b (move o (box (2*l))) σ).toMeasure| ≤ C := by
  obtain ⟨C,hC,h⟩ := arm_radius ht
  refine ⟨C,hC,fun b o l hl hm σ i => ?_⟩
  have hp := Probe.leg_pos (Length.Return.Active.band b) l
  refine (mean_le b o l (2*l) l (by omega)
    (1 / Plan.Scale.leg (XY.freeState b) l) (by positivity) σ i).trans ?_
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hp]
  exact h b l l hl le_rfl (by omega) hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot
