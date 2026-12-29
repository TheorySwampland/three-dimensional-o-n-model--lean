module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label.Square.Axis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single outer-scale price for all three rows after arbitrary
deletions. No estimate on a larger scale is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Excursion

open Filter
open scoped Topology InnerProductSpace

open MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Thermal.Length
open Length.Arrival
open scoped ENNReal Classical

variable {N i j t r m : ℕ} {o z : Site} {q : ↥(box N) → ℝ} {a b x y : ↥(box N)}
variable (τ : Band)
local notation "ν" => XY.freeState τ
local notation "G" => Clock.graph τ N

open Threshold (axial)
open Qualification (amplitude)
variable {C D : ℝ}

structure Scale (i j : ℕ) (C : ℝ) : Prop where
  pos : 0 < C
  ordinary : ∀ {N : ℕ} {q : ↥(box N) → ℝ} {x z : ↥(box N)}, q ≤ 1 →
    (2:ℝ)^i < dist x.val z.val → response (Clock.graph τ N) q x z ≤ C * axial ν (2^j)
  charge : ∀ {N : ℕ} {q : ↥(box N) → ℝ} {x z : ↥(box N)}, q ≤ 1 →
    (2:ℝ)^i < dist x.val z.val →
      four (Clock.graph τ N) x x z z q ≤ C * amplitude ν (2^j)^2
  mixed : ∀ {N : ℕ} {q : ↥(box N) → ℝ} {x a z : ↥(box N)}, q ≤ 1 →
    (2:ℝ)^i < dist x.val z.val → (2:ℝ)^i < dist x.val a.val →
      four (Clock.graph τ N) x x z a q ≤ C * axial ν (2^j) * amplitude ν (2^j)

theorem weakened (hq : q ≤ 1) (x y z w : ↥(box N)) :
    four G x y z w q ≤ fourPoint ν x.val y.val z.val w.val :=
  (Sector.residual_mono G hq _ _).trans (four_le_free (in_band τ.property).1.le x y z w)

theorem width_cube (hr : Adaptive.Record ν (3/2) D j) (hij : i+m = j) :
    NearLeg.width ν (3/2) i ≤ D * ((2:ℝ)^m)^3 * amplitude ν (2^j) := by
  refine (hr.width _ _ hij).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hr.one)) (Real.sqrt_nonneg _))
  rw [← Real.rpow_natCast ((2:ℝ)^m) 3]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (by norm_num)

def cost (D : ℝ) (m : ℕ) (U : ℝ) :=
  max (D^2 * ((2:ℝ)^m)^3) (max ((D * ((2:ℝ)^m)^3)^2) U)

theorem scale (hr : Adaptive.Record ν (3/2) D j) (hij : i+m = j)
    (hu : ∀ x y z : Site, (2:ℝ)^i ≤ ‖y-x‖ → (2:ℝ)^i ≤ ‖z-x‖ →
      fourPoint ν y z x x ≤ C * leg τ j * g τ j) :
    Scale τ i j (cost D m C) := by
  have hp := zero_lt_one.trans_le hr.one
  have ha := Length.Return.Active.band τ
  have hg := ha.axial_pos (2^j)
  have hb := ha.amplitude_pos (2^j)
  refine ⟨lt_of_lt_of_le (by positivity : 0 < D^2 * ((2:ℝ)^m)^3) (le_max_left ..),?_,?_,?_⟩
  · intro N q x z hq hh
    refine (response_le (in_band τ.property).1.le hq x z).trans ?_
    refine (Length.Return.Label.magnetic ha (r := 2^i) ?_).trans
      ((hr.axial_top hij).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hg.le))
    rw [dist_comm] at hh
    exact_mod_cast hh.le
  · intro N q x z hq hh
    refine (weakened τ hq x x z z).trans ?_
    have he : fourPoint ν x.val x.val z.val z.val = Charge.kernel ν (x.val-z.val) := by
      rw [← ha.integral_kernel]
      simp only [fourPoint,sq,div_mul_div_comm]
    rw [he]
    have he' : Charge.axial ν (2^i) = amplitude ν (2^i)^2 :=
      (Real.sq_sqrt (ha.kernel_pos _).le).symm
    refine (Length.Return.Label.charge ha (r := 2^i) ?_).trans ?_
    · exact_mod_cast hh.le
    rw [he']
    have ht := (Adaptive.amplitude_width (ρ := 3/2) i).trans (width_cube τ hr hij)
    refine (pow_le_pow_left₀ (ha.amplitude_pos _).le ht 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) (sq_nonneg _)
  · intro N q x a z hq hh hd
    refine (weakened τ hq x x z a).trans ?_
    rw [fourPoint_swap]
    rw [dist_comm,dist_eq_norm] at hh hd
    refine (hu _ _ _ hh.le hd.le).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) hg.le) hb.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Excursion
end
