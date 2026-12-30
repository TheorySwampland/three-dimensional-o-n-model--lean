module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Laplace.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Laplace.Test
import Mathlib.Tactic.Linarith

/-! Two smooth windows bracket the upper coefficients, including
the half charge at time zero. The continuum readings of both
windows converge to the same random variable. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Laplace

open Critical Filter MeasureTheory
open Planar.Recovery.Plane (future)
open Collision (UnitFn Window)
open QFTInfra.Foundation (Point)
open Actual (term source)
open scoped Topology

variable {Δ A c : ℝ} {H : Point 2 → ℝ} {Q : FieldLaw 2}
    {X : Lp ℝ 2 Q.toMeasure}

theorem source_sum (z : UnitFn) (a : Spacing) (hH : HasCompactSupport H) :
    ReadsSum (term z a H) (source z a H) := by
  filter_upwards [Actual.half_eventually z a hH] with n hn
  rw [← hn]
  exact funext (Actual.half_sum z a H n)

theorem bracket (h : Upper (3-Δ) A H) (hk : HasCompactSupport H) (hA : 0 ≤ A) :
    ∀ᶠ n in atTop, ∀ (z : UnitFn) (a : Spacing), 0 ≤ coefficient z a (h.cut n) ∧
      coefficient z a (h.cut n) ≤ term z a H ∧
      term z a H ≤ coefficient z a (h.cut n + slab Δ A n) := by
  filter_upwards [cover_bound h hk] with n hn z a
  have hp := (Mesh.dose_pos z a).le
  have he (i : Site) (hi : i 0 ≤ 0) : coefficient z a (h.cut n) i = 0 := by
    have ht : sampleAt a i 0 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos a.property.le (Int.cast_nonpos.mpr hi)
    rw [coefficient,Upper.cut_apply,curb_zero
      ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ht).trans zero_le_one),mul_zero,zero_mul]
  refine ⟨fun _ => mul_nonneg ((h.exhaust.window n).2 _) hp,fun i => ?_,fun i => ?_⟩
  · rcases lt_or_ge 0 (i 0) with hi|hi
    · unfold term
      rw [ite_eq_left hi,coefficient,Upper.cut_apply,Mesh.location_upper a hi.le]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (h.nonneg _) (curb_le _ _)) hp
    change coefficient z a (h.cut n) i ≤ _
    rw [he i hi]
    have hh := mul_nonneg (h.nonneg (Mesh.location a i)) hp
    unfold term
    split_ifs <;> first | exact hh | exact div_nonneg hh zero_le_two | exact le_rfl
  by_cases hi : 0 ≤ i 0
  · have hx : 0 ≤ sampleAt a i 0 := mul_nonneg a.property.le (by exact_mod_cast hi)
    have hb : term z a H i ≤ H (Mesh.location a i) * Mesh.dose z a := by
      have hh := mul_nonneg (h.nonneg (Mesh.location a i)) hp
      unfold term
      split_ifs <;> first | exact le_rfl | exact half_le_self hh | exact hh
    refine hb.trans ?_
    rw [Mesh.location_upper a hi]
    exact mul_le_mul_of_nonneg_right (hn _ hx) hp
  have hh := (Sphere.Probe.sum_window (h.exhaust.window n) (slab_window hA Δ n)).2 (sampleAt a i)
  change term z a H i ≤ _
  rw [term,ite_eq_right (mt le_of_lt hi),ite_eq_right (fun h => hi h.ge)]
  exact mul_nonneg hh hp

theorem bracket_limit (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hΔ : Δ ∈ Set.Ioo (0:ℝ) (3/2)) (hA : 0 ≤ A) (h : Upper (3-Δ) A H)
    (hX : DensityReads hu (future.indicator H) X) :
    Tendsto (fun n => reading hu (h.cut n + slab Δ A n)) atTop (𝓝 X) := by
  have ht := (hX.limit hΔ h.exhaust).add (slab_limit hu hΔ hA)
  rw [add_zero] at ht
  exact ht.congr fun _ => (reading_add hu _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Laplace
