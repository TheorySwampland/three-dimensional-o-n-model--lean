module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy.Face
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Decay
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The polynomial cost from the local density and the two faces can
be paid by half the exponential separation rate, before taking the
square root in the truncated moment comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy

open MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed.Construction.Mesh.Root
open Block (region index tile)
open Stress.Fixed (IsBoundedObservable)
open Recovery.Letter (Sensor Word)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ENNReal ProbabilityTheory

open Real (exp log)
open Contact (rate)

variable {B k R : ℕ} {κ C H d : ℝ}

def base (B k : ℕ) (κ C : ℝ) :=
  (1+4*|log κ|)^k * (2^k*(1+exp C * rate B (k*2)^k))

theorem weight_nonneg (B k : ℕ) (κ C : ℝ) (R : ℕ) : 0 ≤ weight B k κ C R := by
  unfold weight rate
  positivity

theorem weight_le (B k : ℕ) (κ C : ℝ) (R : ℕ) :
    weight B k κ C R ≤ base B k κ C * (1+(R:ℝ))^(3*k+3*B*k) := by
  let r := 1+(R:ℝ)
  have hr : 1 ≤ r := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have he : rate B (k*volume R*2)^k = rate B (k*2)^k * r^(3*B*k) := by
    have hx : ((B*(k*volume R*2) : ℕ):ℝ) = ((B*(k*2) : ℕ):ℝ)*r^3 := by
      unfold volume r
      push_cast
      ring
    simp only [rate,hx,mul_pow,pow_mul]
  have hl : (1+4*(r^3*|log κ|))^k ≤ (1+4*|log κ|)^k * r^(3*k) := by
    rw [pow_mul,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [one_le_pow₀ hr (n := 3)]) k
  have ht : 1+exp C * rate B (k*volume R*2)^k ≤
      (1+exp C * rate B (k*2)^k)*r^(3*B*k) := by
    rw [he,add_mul,one_mul,mul_assoc (exp C)]
    exact add_le_add (one_le_pow₀ hr) le_rfl
  unfold base weight
  rw [pow_add,mul_mul_mul_comm _ _ ((1+(R:ℝ))^(3*k))]
  refine mul_le_mul hl ?_ (by unfold rate; positivity) (by positivity)
  rw [mul_assoc ((2:ℝ)^k)]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

theorem decay (B k : ℕ) (κ C H : ℝ) (hH : 0 ≤ H) (hd : 0 < d) :
    ∃ A > (0:ℝ), ∀ R : ℕ,
      Real.sqrt ((1+(R:ℝ))^3 * (2*(H*exp (-(d*R)))) ) * Real.sqrt (weight B k κ C R) ≤
      A * exp (-(d/4*R)) := by
  obtain ⟨K,hK,hk⟩ := Carrier.power_exp (3+(3*k+3*B*k)) (half_pos hd)
  have hb : 0 ≤ base B k κ C := by unfold base rate; positivity
  refine ⟨Real.sqrt (2*H*base B k κ C*K)+1,by positivity,fun R => ?_⟩
  rw [← Real.sqrt_mul (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.exp_pos _).le)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity),sq,← Real.exp_add]
  refine (mul_le_mul_of_nonneg_left (weight_le B k κ C R) (by positivity)).trans ?_
  have he := mul_le_mul_of_nonneg_left (hk R (Nat.cast_nonneg R))
    (by positivity : 0 ≤ 2*H*base B k κ C * exp (-(d*R)))
  rw [pow_add,mul_assoc _ (exp _) (K * _),mul_left_comm (exp _) K,← Real.exp_add,
    show -(d*R)+d/2*R = -(d/4*R) + -(d/4*R) by ring] at he
  exact (by simpa only [mul_assoc,mul_comm,mul_left_comm] using he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy
end
