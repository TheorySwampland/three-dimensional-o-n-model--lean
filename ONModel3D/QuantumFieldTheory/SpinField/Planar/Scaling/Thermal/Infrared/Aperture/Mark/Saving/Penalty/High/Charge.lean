module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Penalty.High.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power.Menu
import Mathlib.Tactic.Positivity

/-! Compare the terminal overflow charge to two seventh moments.
The small cells pay on short paths and the enclosing frame pays on
long paths. Both moments use the same enlarged block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Penalty

open MeasureTheory Filter NonGaussian Bridge Bridge.Chain
open Long.Cone.Calm
open StatisticalMechanics.PhaseDiagram
open Scaling.Record
open Contact (Annulus clock)
open Current.Twist.Row.Aperture
open scoped ENNReal Classical

variable (b : Length.Band) {V : Annulus} {N j k v : ℕ} {τ : ℝ}
local notation "ν" => XY.freeState b
local notation "G" => Clock.graph b N

open Long.Cone.Order
open Prediction (observedSites)

open Relative.Probe (base frame frame_inside frame_outside)

def corner (V : Annulus) (j : ℕ) := base 0 (j + Chosen.depth V)

def level (V : Annulus) (j : ℕ) := 5 + (j + Chosen.depth V)

def thin (V : Annulus) (N j k : ℕ) : Reading ↥(box N) :=
  cellMax (corner V j) (j-k) (5+(k+Chosen.depth V))

def full (V : Annulus) (N j : ℕ) : Reading ↥(box N) :=
  cellMax (corner V j) (level V j) 0

theorem frame_cover (V : Annulus) (j : ℕ) :
    Contact.region V j ⊆ frame 0 (j+Chosen.depth V) := by
  intro x hx
  apply frame_inside
  rw [Prediction.mem_region,sub_zero]
  exact Chosen.box_in ((Chosen.box_room V j).trans (Nat.le_mul_of_pos_left _ (by decide))) hx

private theorem excess_full (V : Annulus) (k : ℕ) (τ : ℝ) {r : ↥(box N) → ℝ} (hr : r ≤ 1) :
    overflow b V N j k τ r ≤ full V N j r := by
  let o := corner V j
  let v := level V j
  have hg : (0 : Fin 3 → ℤ) ∈ Adaptive.tiles 0 := by
    simp [Adaptive.tiles,Fintype.mem_piFinset]
  refine le_trans ?_ (Finset.le_sup (f := fun g => ENNReal.ofReal
    (Marked.stay (observedSites (box N) (Adaptive.tile o v g)) r)) hg)
  rw [show Adaptive.tile o v 0 = frame 0 (j+Chosen.depth V) by
    simp [Adaptive.tile,o,v,corner,level,frame],Marked.stay,
    ENNReal.ofReal_sum_of_nonneg (fun x _ => show 0 ≤ 1-r x from sub_nonneg.mpr (hr x))]
  unfold overflow
  by_cases ho : Chosen.Overflow ν V j k τ r
  · simp only [Chosen.excess,ite_eq_left ho]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => zero_le
    intro x hx
    exact (Prediction.mem_observedSites ..).mpr
      (frame_cover V j ((Prediction.mem_observedSites ..).mp hx))
  simp [Chosen.excess,ho]

private theorem charge {P X Y D : ℝ≥0∞} (hy : P ≤ Y)
    (hx : P = 0 ∨ X ≤ D) :
    X^6 * P ≤ D^7 + Y^7 := by
  rcases hx with h|h
  · simp [h]
  rcases le_total Y D with h'|h'
  · refine le_trans (mul_le_mul' (pow_le_pow_left₀ zero_le h 6) (hy.trans h')) ?_
    rw [← pow_succ]
    exact le_add_of_nonneg_right zero_le
  refine le_trans (mul_le_mul' (pow_le_pow_left₀ zero_le (h.trans h') 6) hy) ?_
  rw [← pow_succ]
  exact le_add_of_nonneg_left zero_le

theorem whole_charge (hjk : k ≤ j) (d : ℝ≥0∞) :
    (d * ENNReal.ofReal (τ * Contact.clock ν j))^6 *
        Delay.whole b j N (overflow b V N j k τ) ≤
      (d * 27)^7 * Delay.whole b j N (fun r => thin V N j k r ^ 7) +
        Delay.whole b j N (fun r => full V N j r ^ 7) := by
  have hm : Measurable fun r => thin V N j k r ^ 7 :=
    (measurable_cellMax ..).pow_const _
  rw [Delay.whole,Delay.whole,Delay.whole,mul_left_comm _ (ENNReal.ofReal _),
    mul_left_comm ((d*27)^7),← mul_add]
  apply mul_le_mul_right
  rw [← final_scale G (overflow_measurable ..),← final_scale G hm,
    ← final_add G (hm.const_mul _)]
  refine final_mono G zero_le_one fun r _ hr => ?_
  refine (charge (D := d * 27 * thin V N j k r) (excess_full b V k τ hr) ?_).trans_eq ?_
  · by_cases h : Chosen.Overflow ν V j k τ r
    · exact Or.inr ((mul_le_mul_right (Chosen.overflow_cell hr hjk h) d).trans_eq
        (mul_assoc d 27 _).symm)
    exact Or.inl (by simp [overflow,Chosen.excess,h])
  rw [mul_pow]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Penalty
end
