module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Gauge.Evaluate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Rough
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The polynomial price of the doubled panel is absorbed by the tail of the primitive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical


open UniqueCFT.Report (Law)
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Balance
open Meet.Taylor (table)
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
open Actual.Update.Ring
open Real (exp)
local notation "Ω" => SpinConfiguration 2


namespace Gauge

open Actual.Update
open Actual.Ancestor.Marginal.Trim (stem stem_cut bud_read)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Recovery.Layer.Band.Tree (grouped)
local notation "τ" => StatisticalMechanics.move
variable {A U : Type} {m N s d k : ℕ} {u : Site} {P : Precision}
    {δ D c C ρ : ℝ} {ν : ProbabilityMeasure Ω}

open scoped Topology

theorem vanish (m d : ℕ) (hD : 0 < D) (hδ : 0 < δ) (hC : 0 ≤ C) :
    Tendsto (fun s : ℕ => rough m d (2*s) D * (C*exp (-(δ*((s+1:ℕ):ℝ)))))
      atTop (𝓝 0) := by
  let a := Integrability.tariff m d
  have ha : 0 ≤ a := Integrability.tariff_nonneg _ _
  have ht : Tendsto (fun s : ℕ => ((s+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hv := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((3*d:ℕ):ℝ) δ hδ).comp ht
  have hb : Tendsto (fun s : ℕ => (a*2^(3*d)*D^d*C) *
      (((s+1:ℕ):ℝ)^(3*d) * exp (-(δ*((s+1:ℕ):ℝ))))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_natCast,mul_zero,neg_mul] using
      hv.const_mul (a*2^(3*d)*D^d*C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb ?_ ?_
  · exact fun s => mul_nonneg (rough_nonneg m d _ hD) (mul_nonneg hC (Real.exp_pos _).le)
  intro s
  have hs : (1:ℝ)+((2*s:ℕ):ℝ) ≤ 2*((s+1:ℕ):ℝ) := by push_cast; linarith
  have hx := (Drift.rough_bound m d (2*s) hD).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs (3*d)) ha)
      (pow_pos hD d).le)
  refine (mul_le_mul_of_nonneg_right hx
    (mul_nonneg hC (Real.exp_pos (-(δ*((s+1:ℕ):ℝ)))).le)).trans_eq ?_
  rw [mul_pow]
  ring

end Gauge


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
