module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.High.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.High.Precision
import Mathlib.Tactic.Positivity

/-! Calibrated matched prediction at every positive even power.
All constants can be fixed before drawing the Gaussian table. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.High

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (betaChi_pos)
open Window.Prediction (magnetic_sq)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {E C γ : ℝ}

theorem bound (a : Calibration ν E C γ) (M : ℝ) (_hm : 0 ≤ M) {p : ℕ} (hp : 0 < p) :
    Bound ν M p := by
  let F := 4*C*C*shrink (2*p) C γ (4*M*E^2)
  have hE := zero_lt_one.trans_le a.one
  have hC := zero_lt_one.trans_le a.profile.one
  have hd := shrink_pos (2*p) C γ (4*M*E^2)
  refine ⟨(F*E)^(2*p),by unfold F; positivity,?_⟩
  intro Λ I hI R A D ξ x hx hD hA hs i
  have hb : betaChi ∈ Set.Icc 0 betaChi := ⟨betaChi_pos.le,le_rfl⟩
  have ht (k) : A.price k ≤ 4*M*E^2 / (((R:ℝ)+1)^3 * (E * Window.Prediction.magnetic ν R)^2) := by
    rw [Window.Prediction.volume a.free,mul_comm (E^2),mul_div_mul_right _ _ (pow_ne_zero 2 hE.ne')]
    exact hs k
  refine (High.at_precision (by positivity : 0 < 2*p) (even_two_mul p) hb a.profile
    a.upper A D ξ hx hD hA ht i).trans_eq ?_
  change (F * (E * Window.Prediction.magnetic ν R))^(2*p) = _
  rw [← magnetic_sq a.free,← pow_mul,← mul_assoc,mul_pow (F*E)]

theorem moment (a : Calibration ν E C γ) (M : ℝ) (hm : 0 ≤ M) (p₀ : ℕ) :
    ∃ p : ℕ, p₀ ≤ p ∧ Bound ν M p :=
  ⟨p₀+1,Nat.le_succ _,bound a M hm (Nat.succ_pos _)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.High
