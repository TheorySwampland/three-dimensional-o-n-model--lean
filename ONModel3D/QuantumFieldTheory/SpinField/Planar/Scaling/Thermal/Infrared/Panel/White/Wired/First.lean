module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Wire.Signal
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Face.Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Wire the exterior at the largest collar radius inside the
requested disk. Both level comparisons use the actual temperature. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired


open Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian.Bridge (freeGraph)
open Thermal.Length (in_band)
open Thermal.Length.Weak (level_pos level_sq left mem_left)
open Thermal.Exclusion.Wall.Response.Vector (outside outside_iff)
open Thermal.Exclusion.Wall.Response.Vector

private theorem comparable (β : Length.Band) {l d : ℕ} (hl : 1 ≤ l)
    (hld : l ≤ d) (hd : d ≤ 64*l) :
    Thermal.Length.Weak.level β l ≤ 512 * Thermal.Length.Weak.level β d := by
  have hb := in_band β.property
  have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (hl.trans hld)
  have hh : (d:ℝ) ≤ 64*l := by exact_mod_cast hd
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (level_pos hb (hl.trans hld)).le)
  rw [mul_pow,level_sq hb,level_sq hb,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul (Thermal.Length.mono hb hld) (pow_le_pow_left₀ hd'.le hh 3)
    (by positivity) (Thermal.Length.positive hb d).le).trans_eq ?_
  ring

private theorem collar (β : Length.Band) {s d R : ℕ} (hs : 1 ≤ s)
    (hr : s ≤ R) (hd : 64*R ≤ d) (N : ℕ) :
    score β s (d+1) N ≤ Arm.Wire.signal (in_band β.property).1.le s R N := by
  have he : outside (d+1) N ⊆ outside (64*R) N := fun _ h =>
    outside_iff.mpr fun hm => outside_iff.mp h (Critical.Cut.box_subset (by omega) hm)
  have hj : Disjoint (left s N) (outside (64*R) N) :=
    Finset.disjoint_left.mpr fun _ hi hj =>
      outside_iff.mp hj (Critical.Cut.box_subset (by omega : s ≤ 64*R-1) (mem_left.mp hi))
  exact Face.enlarge (freeGraph (in_band β.property).1.le (box N)) he hj

theorem first (ht : Current.BoundedTwist) : ∃ B > (0:ℝ), First B := by
  obtain ⟨B,hB,h⟩ := Arm.Wire.harmonic ht
  refine ⟨max 512 (B*512),by positivity,?_⟩
  intro β s d hs hd _
  have hb := in_band β.property
  have hl := level_pos hb hs
  have hp := div_pos (level_pos hb (hs.trans hd)) hl
  rcases le_total d (64*s) with he|he
  · refine Eventually.of_forall fun N => (score_le β s (d+1) N).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_left ..) hp.le))
    rw [← mul_div_assoc,le_div_iff₀ hl,one_mul]
    exact comparable β hs hd he
  let R := d/64
  have hr : s ≤ R := by unfold R; omega
  have he' : 64*R ≤ d := by unfold R; omega
  have hf := comparable β (by omega : 1 ≤ 64*R) he'
    (by unfold R; omega : d ≤ 64*(64*R))
  filter_upwards [h β β.property s R hs hr] with N hN
  refine ((collar β hs hr he' N).trans hN).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) hp.le)
  rw [mul_assoc B,← mul_div_assoc (512:ℝ)]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hf hl.le) hB.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired
end
