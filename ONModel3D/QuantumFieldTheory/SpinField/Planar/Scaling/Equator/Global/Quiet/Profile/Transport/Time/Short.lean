module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Sensor.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Rate
import Mathlib.Tactic.Linarith

/-! Resolve the physical time of the smaller cube exactly.
A report gain absorbs arbitrary powers of the shrinking
radius, uniformly across half the time interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Selection.Observation.Estimate.Discrete.Common
open Equator.Trace.Source.Local.Report.External
open Rigid.Special.WallFilter
open Selection.Network.Eliminate.Origin.Cap
open Selection.Observation.Estimate.Discrete (Raw)
open Selection.Observation.Estimate.Discrete
open Selection.Observation.Estimate.Discrete.Change.Coarse (trajectory)
open Equator.Peak.Wall (terminal tendsto_terminal)
open Selection.Speed (error)
open Real (exp log)
open Linear (Entries)
open scoped Topology

variable {i : Fin 3} {n : ℕ} {x : Point 2}
variable {ν : Grid.Law} {α κ A β P c C ρ D ξ K ε : ℝ} {k : ℕ} {V : ℝ → Raw}

open Selection
variable {δ : ℝ}

theorem terminal_inner (s : ℝ) :
    terminal (s-log 256) = inner (terminal s) := by
  rw [terminal,Real.exp_sub,Real.exp_log (by norm_num),inner,terminal,
    one_div,inv_mul_eq_div]
  apply le_antisymm
  · rw [Nat.le_floor_iff (by positivity),le_div_iff₀ (by norm_num)]
    have h : (⌊exp s / 256⌋₊ * 256 : ℕ) ≤ ⌊exp s⌋₊ := by
      rw [Nat.le_floor_iff (Real.exp_pos s).le,Nat.cast_mul,Nat.cast_ofNat,← le_div_iff₀ (by norm_num)]
      exact Nat.floor_le (by positivity)
    exact_mod_cast h
  exact Nat.floor_mono (div_le_div_of_nonneg_right (Nat.floor_le (Real.exp_pos s).le) (by norm_num))

theorem report_small (hp : Parameters α κ) (hξ : 0 < ξ) (hδ : ξ < 1/200 * (α/20) * κ)
    (hε : 0 < ε) (D : ℝ) (hK : 0 < K) :
    ∀ᶠ t : ℝ in atTop, ∀ s : ℝ, t/2 ≤ s →
      D * reportScale α κ (terminal s)^ε ≤ (1/2) * error ξ t ^ K := by
  have hh := reportScale_bound hp.alpha hp.kappa
  have ht := (report_negligible hh hε hξ hδ (K * 2^ξ)).const_mul D
  have hm : Tendsto (fun t : ℝ => t/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [hm.eventually (eventually_forall_ge_atTop.mpr
    (ht.eventually_le_const (by norm_num : D * 0 < 1/2))),eventually_ge_atTop (0:ℝ)]
    with t hu ht' s hs
  have he := hu s hs
  rw [← mul_div_assoc,div_le_iff₀ (Real.rpow_pos_of_pos (Speed.error_pos ξ s) _)] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have h := Real.rpow_le_rpow ht' (by linarith only [hs] : t ≤ 2*s) hξ.le
  rw [Real.mul_rpow (by norm_num) (by linarith only [ht',hs])] at h
  rw [error,error,← Real.exp_mul,← Real.exp_mul,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left h hK.le]

theorem inner_local (hξ : 0 < ξ)
    (hb : ∀ᶠ t : ℝ in atTop, ∀ u : ℝ, error ξ t ≤ u →
      let n := ⌊u * exp t⌋₊
      Entries n (V t) (Change.bulk (V t) n)) :
    ∀ᶠ s : ℝ in atTop,
      let L := inner (terminal s)
      Entries L (V s) (Change.bulk (V s) L) := by
  filter_upwards [hb,(tendsto_rpow_atTop hξ).eventually_ge_atTop (log 256)]
    with s hs hL L
  have he := hs (exp (-(log 256))) (Real.exp_le_exp.mpr (neg_le_neg hL))
  rw [← Real.exp_add,neg_add_eq_sub] at he
  rw [show L = terminal (s-log 256) from (terminal_inner s).symm]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
