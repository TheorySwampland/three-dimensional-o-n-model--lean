module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Moment

/-! Weighted thermal arm and cap profiles with a strip bound uniform in the temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Solo
open MeasureTheory Filter Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open StatisticalMechanics

variable {p x : ℝ}

open UniqueCFT.Selection UniqueCFT.Selection.Loop

variable {α : ℝ}

theorem angle_weighted (hI : Input) (τ : Length.Band) (ha : 0 < α)
    (hp : 0 < p) (hx : exp x ≤ 1/16) (t : ℝ) :
    Weighted α (fun u => angleRate (Surface.entropy τ) p (u,x)) t := by
  obtain ⟨C,_,hc⟩ := profile_bounds hI τ hp
  have hm := angle_measurable (Surface.strip τ) hp x
  have hh (u : ℝ) := abs_le.mp ((Real.norm_eq_abs _).ge.trans (hc u x hx).2)
  have hi := (weighted_linear ha C C).scale (2*p)
  exact (weighted_between ha hm hi hi (fun u => (hh u).1) (fun u => (hh u).2)).all ha hm t

theorem strip_weighted (hI : Input) (τ : Length.Band) (ha : 0 < α) (t : ℝ) :
    Weighted α (pairLog (Surface.entropy τ)) t := by
  obtain ⟨C,_,hc⟩ := Drift.Bound.pair_at hI τ
  have hm : Measurable (pairLog (Surface.entropy τ)) :=
    (Equator.Loop.Probe.Straight.reading_continuous (Surface.strip τ)).measurable
  exact weighted_between ha hm (weighted_const ha 0 t) (weighted_const ha C t)
    (fun v => by rw [neg_zero]; exact (hc v).1) (fun v => (hc v).2)

theorem strip_bound (hI : Input) (ha : 0 < α) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ τ : Length.Band, ∀ t, smooth α (pairLog (Surface.entropy τ)) t ≤ D := by
  obtain ⟨D,hD,hd⟩ := Drift.Bound.pair hI
  refine ⟨D,hD,fun τ t => ?_⟩
  have h := smooth_mono ha (strip_weighted hI τ ha t) (weighted_const ha D t)
    (fun v => (hd τ v).2)
  simpa only [smooth,integral_mul_const,kernel_mass ha,one_mul] using h

theorem q_weighted (hI : Input) (τ : Length.Band) (ha : 0 < α) (p x t : ℝ) :
    Weighted α (signal (Surface.entropy τ) (q p (exp x))) t :=
  Signal.weighted (Surface.strip τ) (Surface.entropy_reflection τ) ha (Drift.Prefix.straight hI τ ha t)
    (q_measurable measurable_const measurable_const measurable_id)
    (fun _ hθ => q_bound p (exp_pos x) hθ)

theorem cap_weighted (hI : Input) (τ : Length.Band) (ha : 0 < α) (p x t : ℝ) :
    Weighted α (signal (Surface.entropy τ) (cap p (exp x))) t :=
  Signal.weighted (Surface.strip τ) (Surface.entropy_reflection τ) ha (Drift.Prefix.straight hI τ ha t)
    (cap_measurable measurable_const measurable_const measurable_id)
    (fun _ hθ => cap_bound p (exp_pos x) hθ)

theorem cap_nonneg (_hI : Input) (τ : Length.Band) (ha : 0 < α) (p x t : ℝ) :
    0 ≤ smooth α (signal (Surface.entropy τ) (cap p (exp x))) t :=
  smooth_nonneg ha (Profile.nonneg (Surface.strip τ) (fun _ hθ => cap_pos p (exp_pos x) hθ.1)) t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo
end
