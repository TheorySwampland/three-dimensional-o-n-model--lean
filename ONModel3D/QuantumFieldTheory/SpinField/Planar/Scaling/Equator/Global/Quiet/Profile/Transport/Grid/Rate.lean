module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Grid.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Local.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Both center choices have the same mesh powers. Absorb
the inverse fourth power of the marked signal together with
the detector price, retaining half the exponential. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Mesh.Root (Nets)
open Response.Annulus (charge)
open Selection.Observation.Estimate.Discrete.Change
open Selection.Observation.Estimate.Discrete.Common
open Equator.Trace.Source.Local.Report
open Equator.Trace.Source.Local.Report.External
open Equator.Trace.Source.Local.Report.External.Shell (Panel Equipped)
open scoped Topology

variable {ν : Grid.Law} {α κ A D β P K : ℝ} {k n : ℕ}

open Real (exp)
open Rigid.Special.WallFilter.Score (wallCost)

private theorem tails (hp : Parameters α κ) (hA : 1 < A) {d : ℝ} (hd : 0 < d) (D E : ℝ) :
    ∀ᶠ n in atTop,
      let h := reportScale α κ n
      (D * h⁻¹^11 + E * h⁻¹^38) * exp (-(d * depth A h)) ≤
        h * exp (-(d/2 * depth A h)) := by
  have hh := reportScale_bound hp.alpha hp.kappa
  have ht (p : ℕ) := Response.Local.tendsto_tail hh hA (half_pos hd) (p:ℝ)
  have hlim := ((ht 12).const_mul D).add ((ht 39).const_mul E)
  filter_upwards [hlim.eventually_le_const (by simp : D*0+E*0 < 1)] with n hn
  let h := reportScale α κ n
  let M := depth A h
  have hh' : 0 < h := reportScale_pos ..
  have h' : D * (h⁻¹^12 * exp (-(d/2 * M))) + E * (h⁻¹^39 * exp (-(d/2 * M))) ≤ 1 := by
    simp only [Real.rpow_neg (reportScale_pos α κ n).le,Real.rpow_natCast,← inv_pow] at hn
    exact hn
  dsimp only
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left
    (by positivity : 0 ≤ h * exp (-(d/2 * M))) h')
  change (D * h⁻¹^11 + E * h⁻¹^38) * exp (-(d*M)) = _
  rw [show -(d*M) = -(d/2*M) + -(d/2*M) by ring,Real.exp_add]
  field_simp
  ring

theorem price_le (hp : Parameters α κ) (hA : 1 < A) (hβ : 0 < β)
    (W : Grid.Window) (k : ℕ) (K : ℝ) :
    ∀ᶠ n in atTop,
      let h := reportScale α κ n
      centerPrice W k 1 3 h K β (depth A h) ≤ h * exp (-(Rigid.decay β/2 * depth A h)) := by
  let B := Grid.Net.capacity k * (3+4:ℝ)^3 + 2*(1:ℕ)
  let J := Rigid.centerCost (rate W k) (budget W k) 1
  let H (c : ℝ) := 216 * K * B^2 * (1 + readCost (rate W k) (budget W k) c 1)
  let D := H 0+(H 0+H 1)*J
  let E := (1+2*J)*(2 * Rigid.constant (rate W k) (budget W k) 1 * K * Response.Price.span 3 ^ 6 * B ^ 9)
  filter_upwards [tails hp hA (Rigid.decay_pos hβ) D E] with n hn
  refine le_trans (le_of_eq ?_) hn
  unfold centerPrice panelCost wallCost Shell.total Shell.price E D H B J
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
