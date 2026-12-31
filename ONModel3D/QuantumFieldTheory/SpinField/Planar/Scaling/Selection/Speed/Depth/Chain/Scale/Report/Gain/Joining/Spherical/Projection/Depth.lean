module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.High
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Relate every parent width in the calibrated before to
the single terminal radius used by the physical source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

open Atlas Reference.Intermediate

namespace Schedule

variable (s : Resolution) {m j : ℕ} {A τ c : ℝ}

theorem endpoint (m : ℕ) : s.radius m = s.fine (tail s.k m) := by
  rw [Resolution.radius,Resolution.fine,Resolution.width,Nat.cast_mul,Nat.cast_pow,inv_pow,
    ← div_eq_mul_inv,← div_div]

theorem before (h : j ≤ stop s.k m) : s.fine (m-j) ≤ s.radius m := by
  rw [endpoint,Resolution.fine,Resolution.fine]
  apply div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr (s.width_pos _))
  refine Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := s.hb; omega) ?_))
  have := Reference.Intermediate.add s.k m
  omega

theorem location (h : j ≤ stop s.k m) (hc : c ≤ 4) : c / s.width (m-j) ≤ s.radius m :=
  le_trans (div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)) (before s h)

theorem displacement (h : j ≤ stop s.k m) (he : τ*A ≤ 4*log 2) :
    τ*(A/s.width (m-j)) ≤ log 2 * s.radius m := by
  have hp : 0 ≤ log 2 := log_nonneg (by norm_num)
  rw [← mul_div_assoc]
  refine (div_le_div_of_nonneg_right he (Nat.cast_nonneg _)).trans ?_
  rw [mul_comm 4, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (before s h) hp

theorem choose (A : ℝ) : ∃ τ > 0, τ ≤ log 2 ∧ τ*A ≤ 4*log 2 := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu : Tendsto (fun t : ℝ => t*A) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using ht.mul_const A
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioo 0 (log 2) := Ioo_mem_nhdsGT hp
  obtain ⟨t,ht',he⟩ := (hh.and (hu.eventually_le_const
    (by positivity : 0 < 4*log 2))).exists
  exact ⟨t,ht'.1,ht'.2.le,he⟩

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
