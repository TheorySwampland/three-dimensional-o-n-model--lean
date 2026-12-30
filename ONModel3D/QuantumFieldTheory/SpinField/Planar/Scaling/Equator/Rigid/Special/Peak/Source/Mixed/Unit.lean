module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Grid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The smoothed magnetic unit and the exact axial unit agree in
the scaling limit of the same visit. Evaluate the smoothed unit at
the logarithm of the terminal integer to match both roundings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh mesh_vanishing mesh_val)
open Thermal.Exclusion.Detection.Mixing (Priced)
open scoped Topology

open Peak.Wall (terminal tendsto_terminal)
open Equator.Quiet.Profile (width amp smooth bump level bump_limit smooth_lipschitz)
open Selection.Speed (spacing)
open Equator.Rigid (axialUnit)
open Critical.Interaction (Scales)
open NonGaussian.Threshold (axial_pos)
open Axis.Purity.Insert (Grid)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν u t) {Δ : ℝ}

def calibration (i : ℕ) := (axialUnit hν (g.a i)).val * amp ν (t i)

theorem grid_spacing (i : ℕ) : g.a i = spacing (t i) := by
  apply Subtype.ext
  rw [g.scale]
  exact (exp_neg _).symm

private theorem log_terminal (ht : Tendsto t atTop atTop) :
    Tendsto (fun i => log (terminal (t i) : ℝ) - t i) atTop (𝓝 0) := by
  have hh := (tendsto_nat_floor_div_atTop.comp (tendsto_exp_atTop.comp ht)).log one_ne_zero
  rw [log_one] at hh
  refine hh.congr' ?_
  filter_upwards [(tendsto_terminal.comp ht).eventually_gt_atTop 0] with i hi
  change 0 < terminal (t i) at hi
  change log ((terminal (t i) : ℝ) / exp (t i)) = _
  rw [log_div (Nat.cast_ne_zero.mpr hi.ne') (exp_pos _).ne', log_exp]

theorem level_floor (hP : g.Q ∈ primaryLaws ν g.F g.p) (hs : Scales g.Q Δ) :
    Tendsto (fun i => smooth ν bump (t i) - level ν (log (terminal (t i) : ℝ))) atTop (𝓝 0) := by
  let r (i : ℕ) := log (terminal (t i) : ℝ)
  let L := law ν g.F (probeUnit ν g.F g.p) ∘ spacing
  have h₁ : Tendsto (L ∘ t) atTop (𝓝 g.Q) :=
    g.limit.congr fun i => by rw [grid_spacing]; rfl
  have h₂ := log_terminal g.speed
  have h₃ : Tendsto r atTop atTop :=
    (g.speed.atTop_add h₂).congr fun _ => add_sub_cancel ..
  have h₄ : Tendsto (L ∘ r) atTop (𝓝 g.Q) := by
    refine (primary_shift hν g.raw g.probe t g.speed g.Q hP h₁ _ 0 h₂).congr fun i => ?_
    rw [add_sub_cancel]
    rfl
  have h₅ := bump_limit hν g.raw g.probe hP.1 hs h₃
    (Insertion.primary_mesh hν g.raw g.probe hP h₃ h₄) 0
  simp only [add_zero, mul_zero, neg_zero] at h₅
  obtain ⟨C, _, hc⟩ := smooth_lipschitz hν
  have hv : Tendsto (fun i => smooth ν bump (r i) - smooth ν bump (t i)) atTop (𝓝 0) := by
    have hh := h₂.abs.const_mul C
    rw [abs_zero, mul_zero] at hh
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hh)
    rw [Real.norm_eq_abs]
    exact hc _ _
  simpa only [sub_sub_sub_cancel_left, sub_zero] using h₅.sub hv

theorem calibration_limit (hP : g.Q ∈ primaryLaws ν g.F g.p) (hs : Scales g.Q Δ) :
    Tendsto (calibration g) atTop (𝓝 1) := by
  have hh := ((level_floor g hP hs).div_const 2).rexp
  rw [zero_div, exp_zero] at hh
  refine hh.congr' ?_
  filter_upwards [(tendsto_terminal.comp g.speed).eventually_gt_atTop 0,
    g.vanishing.eventually_le_const zero_lt_one] with i hi hi'
  change 0 < terminal (t i) at hi
  have hw : Equator.Quiet.Profile.width (log (terminal (t i) : ℝ)) = terminal (t i) := by
    rw [Equator.Quiet.Profile.width, exp_log (Nat.cast_pos.mpr hi), Nat.ceil_natCast]
  have hr : meshRadius (g.a i) = terminal (t i) := by
    rw [meshRadius_eq_floor hi', g.scale, inv_inv]
    rfl
  have he : 0 < NonGaussian.Threshold.axial ν (terminal (t i)) / 2 :=
    half_pos (axial_pos hν _)
  rw [sub_div, exp_sub, level, hw, calibration, amp, axialUnit]
  change _ = (√(NonGaussian.Threshold.axial ν (meshRadius (g.a i)) / 2))⁻¹ * _
  rw [hr, Real.sqrt_eq_rpow, Real.rpow_def_of_pos he, mul_one_div, div_eq_inv_mul]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed
end
