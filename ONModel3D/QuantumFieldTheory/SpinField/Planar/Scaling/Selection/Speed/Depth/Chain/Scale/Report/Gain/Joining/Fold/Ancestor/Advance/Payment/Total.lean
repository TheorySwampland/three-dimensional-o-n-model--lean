module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Payment.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Spend half the decay on the growth of the finite walk, retaining the other half uniformly in the polynomial order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Payment

open Real
variable {k t M : ℕ} {B H δ : ℝ}

theorem total (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ γ > (0:ℝ), ∃ ρ > (0:ℝ), ∀ {K : ℝ}, 1 ≤ K → ∀ a : ℕ,
    ∃ C > (0:ℝ), ∃ d : ℕ, ∀ {t M : ℕ} {H : ℝ}, t ≤ M → 0 < H →
    let B := K*(1+(M:ℝ))^a*exp (γ*t)
    let δ := exp (-(c*t))
    bill k t (2*crossPrice (B*δ) B (B*H) (B*H*δ)) (4*B+1) B (B*H*δ) B (B*H*δ) B ≤
      C*(1+M:ℝ)^d*exp (-(ρ*t))*H := by
  let p := 2*k+6
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (by unfold p; omega)
  let γ := c/2 / (p:ℝ)
  have hg : 0 < γ := div_pos (half_pos hc) hp
  refine ⟨γ,hg,c/2,half_pos hc,?_⟩
  intro K hK a
  have hK' := zero_lt_one.trans_le hK
  refine ⟨12*51^k*K^p,by positivity,k+1+a*p,?_⟩
  intro t M H ht hH B δ
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hK
      (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))))
    (one_le_exp_iff.mpr (by positivity))
  have hx : exp (γ*t)^p * δ = exp (-(c/2*t)) := by
    rw [← exp_natCast_mul,show δ = exp (-(c*t)) from rfl,← exp_add,← mul_assoc]
    rw [show (p:ℝ)*γ = c/2 from mul_div_cancel₀ _ hp.ne']
    congr 1
    ring
  refine (polynomial (k := k) hB ht hH.le (exp_pos (-(c*t))).le).trans_eq ?_
  change 12*51^k*(1+M:ℝ)^(k+1)*B^p*δ*H = _
  rw [← hx,pow_add (1+M:ℝ) (k+1) (a*p)]
  unfold B
  rw [mul_pow,mul_pow,← pow_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Payment
end
