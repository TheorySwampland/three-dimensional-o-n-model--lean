module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Fund
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Make every signed transition cost negligible on one linearly long arm at the same clock. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Clock

open Finset Filter WordJet TreeJet
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open Real (exp log)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] {b : Book κ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {D A₀ C b₀ q δ χ : ℝ} {B : ℕ}
    {a : Arm.Rate} {u : Setting ν b D (A₀+1) (C+1) q a}
    {L j n k : ℕ} {M H c A E K Z σ : ℝ}

variable {p : Fund ν b D A₀ C b₀ B} (t : Budget p.u k L A σ)

theorem tiny (hc : 0 < c) :
    Tendsto (fun j : ℕ => exp (-c*j)) atTop (𝓝 0) := by
  have hj : Tendsto (fun j : ℕ => c*(j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  simpa only [Function.comp_def,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hj

theorem large (hA : 0 < A) (Z : ℝ) : ∀ᶠ j : ℕ in atTop, Z ≤ exp (A*j) :=
  (Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hA)).eventually_ge_atTop Z

theorem beginning (hA : σ < A) :
    ∀ᶠ j : ℕ in atTop, 6 * exp (σ*j) ≤ exp (A*j) := by
  filter_upwards [large (sub_pos.mpr hA) 6] with j hj
  refine (mul_le_mul_of_nonneg_right hj (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,sub_mul,sub_add_cancel]

include t in
theorem tolerances :
    ∀ᶠ j : ℕ in atTop, exp (-((j:ℝ)^2)) ≤ exp (-t.c*j) ∧
      exp (-t.c*j) ≤ Layout.precision p.u ∧
      p.u.H*(p.u.Z*exp (-t.c*j)*p.u.cap) ≤ p.δ/2 := by
  have ht := tiny t.positive
  have he : Tendsto (fun j : ℕ => p.u.H*(p.u.Z*exp (-t.c*j)*p.u.cap)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      (((ht.const_mul p.u.Z).mul_const p.u.cap).const_mul p.u.H)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop t.c,
    ht.eventually_lt_const (Layout.precision_pos p.u),
    he.eventually_lt_const (half_pos p.slack.positive)]
    with j hj ha hb
  refine ⟨Real.exp_le_exp.mpr ?_,ha.le,hb.le⟩
  rw [neg_mul,sq]
  exact neg_le_neg (mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Clock
end
