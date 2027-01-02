module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Slack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Price.Setting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Choose two intermediate unscaled contractions before fixing the order and the terminal tolerances. -/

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

theorem rates (hB : 1 < B) (hb : 3 < b₀) :
    ∃ q r : ℝ, 0 < q ∧ (B:ℝ)^(-b₀) < q ∧ q < r ∧ r ≤ 1 ∧ (B:ℝ)^3*r < 1 := by
  have h : 1 < (B:ℝ) := Nat.one_lt_cast.mpr hB
  have hp := zero_lt_one.trans h
  have he : ((B:ℝ)^3)⁻¹ = (B:ℝ)^(-((3:ℕ):ℝ)) := by
    rw [Real.rpow_neg hp.le,Real.rpow_natCast]
  have hg : (B:ℝ)^(-b₀) < ((B:ℝ)^3)⁻¹ := by
    rw [he]
    exact Real.rpow_lt_rpow_of_exponent_lt h (neg_lt_neg (by simpa using hb))
  obtain ⟨r,hr,hr'⟩ := exists_between hg
  obtain ⟨q,hq,hq'⟩ := exists_between hr
  refine ⟨q,r,(Real.rpow_pos_of_pos hp _).trans hq,hq,hq',hr'.le.trans ?_,?_⟩
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ h.le)
  exact (mul_lt_mul_of_pos_left hr' (by positivity)).trans_eq
    (mul_inv_cancel₀ (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Clock
end
