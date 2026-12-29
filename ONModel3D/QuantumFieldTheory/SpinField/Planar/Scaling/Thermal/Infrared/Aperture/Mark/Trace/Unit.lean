module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace.Patch

/-! Two time marks inside the same dyadic cube. The inverse endpoint
normalizer is kept outside all the comparisons on the free graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace

open Filter
open scoped Topology InnerProductSpace

open MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Long.Cone.Order
open Bridge.Chain.Marks (lag)
open Scaling.Record
open Contact (Annulus clock)
open Current.Twist.Row.Aperture.Chosen (ends)
open Current.Twist.Row.Aperture.Late (tube tube_seen tube_anti)
open Prediction (observedSites)
open Relative (block)
open scoped ENNReal Classical

variable {N v j t i s n d m : ℕ} {V : Annulus}

open Long.Cone.Calm (onSet cellMax crossing ballClock measurable_crossing measurable_cellMax
  measurable_ballClock crowd crowd_le measurable_crowd quota)
open Current.Twist.Row.Aperture.Chosen renaming volume → content
variable (τ : Length.Band)
local notation "ν" => XY.freeState τ

def capital (v : ℕ) := (ENNReal.ofReal (Contact.unit ν v))⁻¹

def standard (v N : ℕ) (x : ↥(box N)) : ℝ :=
  if x ∈ disk v N then 1 / clock ν v else 0

def sample (v N : ℕ) (x : ↥(box N)) := ENNReal.ofReal (standard τ v N x)

def exposure (v : ℕ) (P : (↥(box N) → ℝ) → Set ↥(box N)) :=
  part (Clock.graph τ N) (ends v) [sample τ v N] (sample τ v N) (ends v) P 1

def excess (v n : ℕ) (P : (↥(box N) → ℝ) → Set ↥(box N)) :=
  mass (Clock.graph τ N) (ends v) [sample τ v N] (fun u r => crowd P n r * Long.Cone.Order.leg (Clock.graph τ N) (ends v) u r) 1

theorem standard_nonneg (v N : ℕ) : 0 ≤ standard τ v N := by
  intro y
  have := Clock.clock_pos τ v
  simp only [standard,Pi.zero_apply]
  split <;> positivity

theorem standard_le (v N : ℕ) (y : ↥(box N)) : standard τ v N y ≤ 1 / clock ν v := by
  have := Clock.clock_pos τ v
  unfold standard
  split
  · exact le_rfl
  · positivity

theorem capital_iff (v : ℕ) {a b : ℝ≥0∞} :
    a ≤ b * capital τ v ↔ ENNReal.ofReal (Contact.unit ν v) * a ≤ b := by
  rw [capital,← div_eq_mul_inv,ENNReal.le_div_iff_mul_le
    (.inl (ENNReal.ofReal_pos.mpr (Mark.unit_pos τ v)).ne') (.inl ENNReal.ofReal_ne_top),mul_comm]

theorem whole_iff (v N : ℕ) {X : Reading ↥(box N)} {b : ℝ≥0∞} :
    final (Clock.graph τ N) (ends v) [] (ends v) X 1 ≤ b * capital τ v ↔ Delay.whole τ v N X ≤ b :=
  capital_iff τ v

theorem sample_lag (v N : ℕ) (s : ↥(box N) → ℝ) :
    lag (sample τ v N) 1 s = ENNReal.ofReal (1/clock ν v) * ballClock 1 (disk v N) s := by
  rw [ballClock,Finset.mul_sum]
  simp only [lag,sample,standard,apply_ite ENNReal.ofReal,ENNReal.ofReal_zero,
    ite_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]

theorem disk_clock (v : ℕ) {s : ↥(box N) → ℝ} (hs : s ≤ 1) :
    ballClock 1 (disk v N) s = ENNReal.ofReal (Marked.stay (disk v N) s) := by
  rw [Marked.stay,ENNReal.ofReal_sum_of_nonneg (fun x _ => show 0 ≤ 1 - s x from sub_nonneg.mpr (hs x))]
  rfl

theorem order_bound (v N : ℕ) {X : Reading ↥(box N)} (hX : Measurable X) :
    final (Clock.graph τ N) (ends v) [sample τ v N] (ends v) X 1 ≤
      ENNReal.ofReal (1/clock ν v) * final (Clock.graph τ N) (ends v) [] (ends v)
        (fun s => ballClock 1 (disk v N) s * X s) 1 := by
  rw [← final_scale _ (show Measurable fun s => ballClock 1 (disk v N) s * X s from (measurable_ballClock _ _).mul hX)]
  simpa only [tally,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,sample_lag,mul_assoc] using
    final_order (Clock.graph τ N) (σ := ends v) (τ := ends v) zero_le_one [sample τ v N] hX

theorem exposure_cover (V : Annulus) (v i N : ℕ) :
    exposure τ v (strip (N := N) V v (i+1)) ≤
      exposure τ v (shell (N := N) V v i) + exposure τ v (strip (N := N) V v i) := by
  refine Long.Cone.Calm.part_cover (Clock.graph τ N) zero_le_one (shell_seen V v i) fun r x hx => ?_
  exact (em (x ∈ strip V v i r)).elim Or.inr (fun h => Or.inl ⟨hx,h⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace
end
