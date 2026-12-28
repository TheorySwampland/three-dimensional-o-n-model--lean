module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A normalized one-arm bound independent of the fixed outer dilation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint

open Critical Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction
open scoped Topology
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open Critical.Drop (axial)
open Stress (position)
open Visible.Endpoint (centers steps steps_upper steps_limit steps_pos outerWidth)

variable {S : LatticeFamily} {P : FieldLaw 2} {b : ℕ → Length.Band}
    {a z : ℕ → Spacing} {p : ℕ → ℕ+} {Δ t : ℝ}

open Length.Weak (level_sq)
open Dose (arm)

/-- The same upper bound works for every fixed outer dilation. The
threshold index is allowed to depend on that dilation. -/
theorem arm_bound (hS : IsRawField S) (h : Reheat.Realization S b a z P)
    (hs : Scales P Δ) (hp : Tendsto (fun i => (a i).val * (p i).val) atTop (𝓝 1))
    (ht : 0 < t) :
    ∃ A > (0 : ℝ), ∀ n : ℕ, ∀ᶠ i in atTop,
      (unit (z i) Δ n).val *
        arm (b i) (box (steps t (outerWidth (p i) n) - 1)) 0 ≤ A := by
  obtain ⟨H, hH, hlevel⟩ := arm_level Current.bounded_twist
  obtain ⟨η, hη, c, hc, _, _, hg⟩ := Length.Remote.growth Current.bounded_twist
  obtain ⟨N, d, _, hd, hden⟩ := hg.density hη hc
  let L := 2 * t ^ (-2 * Δ) + 1
  have hL : 0 < L := by unfold L; positivity
  have hH' := zero_lt_one.trans_le hH
  refine ⟨H * Real.sqrt (L / d), by positivity, fun n => ?_⟩
  have hq := (Visible.Endpoint.grows n).comp (width_top h.fine hp)
  have hr : Tendsto (fun i => steps t (outerWidth (p i) n)) atTop atTop :=
    (tendsto_nat_floor_mul_atTop _ ht).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_PNat_val_atTop_atTop.comp hq))
  filter_upwards [hr.eventually_ge_atTop (max 2 N), cutoff h hp ht n,
    (unit_axis hS h hs hp ht n).eventually_le_const (lt_add_one _)] with i hi hm hu
  let r := steps t (outerWidth (p i) n)
  let w := (unit (z i) Δ n).val
  have hw : 0 < w := (unit (z i) Δ n).property
  have hb := Length.in_band (b i).property
  have ha : d * Length.Weak.level (b i) r ^ 2 ≤ axial (XY.freeState (b i)) r := by
    rw [level_sq hb]
    exact hden _ (b i).property r ((le_max_right _ _).trans hi) hm
  have hv : w * Length.Weak.level (b i) r ≤ Real.sqrt (L / d) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [mul_pow, Real.sq_sqrt (by positivity), le_div_iff₀ hd]
    calc
      _ = w ^ 2 * (d * Length.Weak.level (b i) r ^ 2) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left ha (sq_nonneg w)).trans hu
  exact (mul_le_mul_of_nonneg_left
    (hlevel _ hb r ((le_max_left _ _).trans hi)) hw.le).trans
      ((mul_left_comm w H _).trans_le (mul_le_mul_of_nonneg_left hv hH'.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint
end
