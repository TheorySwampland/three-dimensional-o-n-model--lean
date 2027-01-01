module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Correction.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Inverse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Turn coefficient moments into a jet moment, then pass through the formal exponential or reciprocal. The order loss is fixed before choosing any rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Correction

open Finset PowerSeries WordJet UniqueCFT.Report
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier.Balance hiding weight
open scoped Classical
local notation "E₀" => Chain.Scale.Report.Gain.Carrier.Balance.expect

variable {A I Ω : Type} {N k r n : ℕ} {M D B : ℝ}

variable [Fintype Ω] {p : Law Ω} {F : Ω → Direction}

theorem stack (hr : 0 < r) (hM : 0 ≤ M)
    (h : ∀ i ≤ k, Moment p r M (fun y => coeff i (F y))) :
    BoundedJet p k r ((k+1:ℝ)*M) F := by
  have he := Moment.sum (range (k+1)) (F := fun i y => |coeff i (F y)|) hr hM
    (fun i hi => (h i (mem_range_succ_iff.mp hi)).dom (fun _ => (abs_abs _).le))
  simpa only [BoundedJet,testNorm,radius_eq,realNorm_eq,abs_one,one_pow,mul_one,card_range,
    Nat.cast_add,Nat.cast_one] using he

theorem plus_power (hr : 0 < r) (h : BoundedJet p k ((k+1)*r) M F) :
    Moment p r ((1+M)^(k+1)) (fun x => (1+testNorm k 1 (F x))^k) := by
  have hn := (show Moment p ((k+1)*r) M _ from h).nonneg
  have h₁ : Moment p ((k+1)*r) 1 (fun _ => 1) := Moment.uniform _ _ zero_le_one (by simp)
  have h₂ := sharp_add (by positivity) h₁ h
  refine Moment.dom (f := fun x => (1+testNorm k 1 (F x))^(k+1)) ?_ ?_
  · exact ⟨by positivity,by simpa only [abs_pow,← pow_mul] using h₂.bound⟩
  intro x
  rw [abs_pow,abs_pow]
  exact pow_le_pow_right₀ (le_trans (le_add_of_nonneg_right (apply_nonneg ..))
    (le_abs_self _)) (Nat.le_succ _)

def cost (k : ℕ) (M : ℝ) := (k+1:ℝ)*(1+M)^(k+1)

theorem tilt (hr : 0 < r) (hf : ∀ x, constantCoeff (F x) = 0)
    (h : BoundedJet p k ((k+1)*r) M F) :
    BoundedJet p k r (cost k M) (fun x => Shield.tilt (F x)) := by
  refine ((plus_power hr h).mul (g := fun _ => k+1) (by positivity : 0 ≤ (k+1:ℝ))
    (fun _ => (abs_of_pos (by positivity)).le)).dom fun x => ?_
  rw [abs_of_nonneg (apply_nonneg ..)]
  exact (Shield.tilt_cost (hf x) _).trans (le_abs_self _)

def reciprocal (k : ℕ) (M : ℝ) := (2^k*2) * (1+M)^(k+1)

theorem inverse (hr : 0 < r) (hf : ∀ x, constantCoeff (F x) = 1)
    (h : BoundedJet p k ((k+1)*r) M F) :
    BoundedJet p k r (reciprocal k M) (fun x => (F x)⁻¹) := by
  refine ((plus_power hr h).mul (g := fun _ => 2^k*2) (by positivity : 0 ≤ (2:ℝ)^k*2)
    (fun _ => (abs_of_pos (by positivity)).le)).dom fun x => ?_
  rw [abs_of_nonneg (apply_nonneg ..)]
  refine (Word.Density.inverse_bound k _ (hf x)).trans (le_trans (le_of_eq ?_) (le_abs_self _))
  rw [mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Correction
end
