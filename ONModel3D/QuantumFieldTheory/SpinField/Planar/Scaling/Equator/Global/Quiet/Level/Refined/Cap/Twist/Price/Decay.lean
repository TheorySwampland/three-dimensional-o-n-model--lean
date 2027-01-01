module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed polynomial growth exponent and a positive vacuum exponent
give geometric decay of the primary response, uniform in the outer disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price

open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
open Cap.Local (response)
open Refined.Blend (Affine Growth fee)
open Corner.Mix (reading reading_mono reading_nonneg)
open scoped InnerProductSpace ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M D A B : VonNeumannAlgebra H} {Ω : H} {δ C P : ℝ} {F : H → ℝ}

open Real Set
open UniqueCFT.Modular (Cyclic)

variable {u : Cyclic M Ω} {v : Cyclic M.commutant Ω} {z w : H} {m N : ℕ}
    {b d e K t : ℝ}

/-- Dependence on the geometric growth constant, the vacuum price, the
test bound and the degree of the preparation estimate. -/
def amount (P C K d : ℝ) (m : ℕ) :=
  (C+2 + 162*(P+8)*Projection.budget (m+1)) * K * 2^d

theorem amount_nonneg (hp : 0 ≤ P) (hc : 0 ≤ C) (hk : 0 ≤ K) (d : ℝ) (m : ℕ) :
    0 ≤ amount P C K d m := by
  have hb := Projection.budget_nonneg (m+1)
  unfold amount
  positivity

theorem decay [TopologicalSpace.SeparableSpace H]
    (hΩ : ‖Ω‖ = 1) (hi : join (join D A) B ≤ M)
    (g : Growth M Ω D A B (P*t^(-b)) m) (h : Form.Triple D A B) (hp : 0 ≤ P)
    (he : 0 < e) (hb : 0 ≤ b) (ht : t ∈ Ioc (0:ℝ) 1)
    (hq : chargeAt Ω D (join D A) B ≤ ENNReal.ofReal (C * t^(4*e))) (hc : 0 ≤ C)
    (hw : Reads u v (Blend.fee D A B Ω) w)
    (hr : ‖w‖ ≤ 162*(P*t^(-b)+8)*Projection.budget (m+1))
    (hk : 0 ≤ K)
    (ha : ∀ R : ℝ, 2 ≤ R → ∃ Y : Row.self M.commutant,
      expect Ω Y.val = 0 ∧ ‖Y‖ ≤ K * R^d ∧ ‖Row.opposite u v Y - z‖ ≤ K * R^(d-(N:ℝ)))
    (hN : ∃ T : ℝ, 2 ≤ T ∧ t^(2*e)*T^d ≤ 2^d*t^e ∧ t^(-b)*T^(d-(N:ℝ)) ≤ 2^d*t^e) :
    |(⟪w,z⟫_ℂ).re| ≤ amount P C K d m * t^e := by
  obtain ⟨T,hT,h₁,h₂⟩ := hN
  have h₀ := ht.1
  have hu : 0 < T := by linarith only [hT]
  have hv : t^(4*e) = (t^(2*e))^2 := by
    rw [← rpow_mul_natCast h₀.le]
    push_cast
    ring_nf
  rw [hv] at hq
  have hs := project hΩ hi g h (by positivity)
    (rpow_le_one h₀.le ht.2 (by positivity)) hq hc hw hr hT ha
  have hl : 1 ≤ t^(-b) := by
    rw [← rpow_zero t]
    exact rpow_le_rpow_of_exponent_ge h₀ ht.2 (neg_nonpos.mpr hb)
  have hy : P*t^(-b)+8 ≤ (P+8)*t^(-b) := by linarith only [hl]
  have hm := Projection.budget_nonneg (m+1)
  have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 162)) hm)
    (show 0 ≤ K*T^(d-(N:ℝ)) by positivity)
  refine hs.trans ((add_le_add le_rfl hx).trans ?_)
  unfold amount
  have hp₁ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (C+2)*K by positivity)
  have hp₂ := mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ 162*(P+8)*Projection.budget (m+1)*K by positivity)
  linarith only [hp₁,hp₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price
end
