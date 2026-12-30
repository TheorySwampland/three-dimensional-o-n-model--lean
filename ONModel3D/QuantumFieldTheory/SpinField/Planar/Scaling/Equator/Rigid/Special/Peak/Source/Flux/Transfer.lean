module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Propagate the true polar charge through the visit. At a fixed
positive observation radius the two inverse powers are canceled
and a strictly positive power of the small inner radius remains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Entries)
open Selection.Speed (spacing)
open Selection.Observation.Estimate.Discrete (Raw tensor)
open WallFilter (Polar Scalar Reading)
open scoped Topology

open Primitive (Access Control)

private theorem propagated (g : Control) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (t K P M : ℝ) :
    g.C * (exp ((2 + 4*g.δ) * g.span) *
      exp (-(2 + 4*g.δ) * (t + log v - (t + log (128*u)))) * (K * P * M / u^2)) =
      g.C * exp ((2 + 4*g.δ) * g.span) * (128:ℝ)^(2 + 4*g.δ) * K *
        P * M * u^(4*g.δ) * v^(-(2 + 4*g.δ)) := by
  have he : -(2 + 4*g.δ) * (t + log v - (t + log (128*u))) =
      log (128*u) * (2 + 4*g.δ) + log v * (-(2 + 4*g.δ)) := by ring
  rw [he, exp_add, ← rpow_def_of_pos (by positivity : 0 < 128*u),
    ← rpow_def_of_pos hv, mul_rpow (by norm_num) hu.le, Real.rpow_add hu,
    Real.rpow_two]
  field_simp

theorem transfer (g : Control) : ∃ C > (0 : ℝ),
    ∀ {F : Frame} {U : Raw} {u v P M : ℝ} {Z : Observable}
      {Y : ℝ → FieldLaw 2} {O : Set (FieldLaw 2)} {T : ℝ},
    IsFreeBoundaryState betaChi F.ν → 0 < u → 128 ≤ u * exp F.t →
    CubicTensor U → Scalar F.A →
    Entries (exp F.t) u P (Count.corrected (spacing F.t) U F.A) →
    Scalar Z → IsBoundedObservable Z → DependsOn Z (box (Count.inner (exp F.t) u) : Set Site) →
    u^3 * prediction Z (Count.inner (exp F.t) u) ≤ M →
    Access g F.ν Y O T → T ≤ F.t + log (128*u) → 128*u ≤ v →
    (∀ x ∈ Icc (F.t + log (128*u)) (F.t + log v), Y x ∈ O) →
    WallFilter.m (v * exp F.t) (marked F U u Z) ≤
      C * P * M * u^(4*g.δ) * v^(-(2 + 4*g.δ)) := by
  obtain ⟨K, hK, hk⟩ := estimate
  have hc := g.pos
  refine ⟨g.C * exp ((2 + 4*g.δ) * g.span) * (128:ℝ)^(2 + 4*g.δ) * K, by positivity, ?_⟩
  intro F U u v P M Z Y O T hν hu hR hU hA E hZ hb hs hp h ha hv hY
  obtain ⟨hpol, hr, hm⟩ := hk hν hu hR hU hA E hZ hb hs hp
  have hv' : 0 < v := lt_of_lt_of_le (by positivity) hv
  have ht : F.t + log (128*u) ≤ F.t + log v :=
    add_le_add_right (log_le_log (by positivity) hv) _
  have he : exp (F.t + log (128*u)) = 128*u*exp F.t := by
    rw [exp_add, exp_log (by positivity), mul_comm]
  have he' : exp (F.t + log v) = v*exp F.t := by
    rw [exp_add, exp_log hv', mul_comm]
  have hu' := h.polar_transfer ha ht hY (V := marked F U u Z) (by rwa [he]) hpol
  rw [he, he'] at hu'
  refine hu'.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm
    (by positivity)) hc.le).trans_eq ?_)
  exact propagated g hu hv' _ _ _ _


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux
end
