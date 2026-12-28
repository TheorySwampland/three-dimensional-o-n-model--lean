module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare.Report
import Mathlib.Tactic.Linarith

/-! Absorb one fixed exponential growth rate into the square of the actual speed on each time window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare

open Filter Real Meet
open scoped Topology

variable {ι X : Type*} [NormedAddCommGroup X] {l : Filter ι}
    {w r : ι → ℝ} {u : ι → ℤ → ℝ} {y : ι → ℤ → X} {m : ℕ} {L C γ : ℝ}

theorem Cost.of_growth (hw : PositiveScale l w) (hγ : 0 ≤ γ) (hC : 0 < C)
    (hr : ∀ᶠ s in l, 2*γ*r s ≤ window w s)
    (hu : ∀ᶠ s in l, ∀ j : ℤ, (j.natAbs:ℝ) ≤ r s →
      |u s j| ≤ C * w s * exp (γ * j.natAbs)) :
    Cost l w r u := by
  refine ⟨C^2 * exp 1,by positivity,?_⟩
  filter_upwards [hw.pos,hr,hu] with s hs ht hv j hj
  have he : exp (2 * (γ * j.natAbs)) * w s ≤ exp 1 := by
    conv_lhs => rhs; rw [← exp_log hs]
    rw [← exp_add,exp_le_exp]
    unfold window at ht
    linarith only [ht,mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 2*γ)]
  have hh := pow_le_pow_left₀ (abs_nonneg _) (hv j hj) 2
  rw [sq_abs,mul_pow,mul_pow,← exp_natCast_mul,Nat.cast_ofNat] at hh
  refine hh.trans ?_
  calc
    _ = C^2 * (exp (2 * (γ * j.natAbs)) * w s) * w s := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (sq_nonneg _)) hs.le

/-- One growth exponent, chosen after the fixed multiple of the time window,
suffices for all relative error tolerances used inside that window. -/
theorem cost (hw : PositiveScale l w) (hm : 0 < m) (hL : 0 < L)
    (hγ : 0 ≤ γ) (hγ' : 2*γ*L*m ≤ 1) (hC : 0 < C)
    (hu : ∀ᶠ s in l, ∀ j : ℤ, (j.natAbs:ℝ) ≤ L * (m * window w s) →
      |u s j| ≤ C * w s * exp (γ * j.natAbs)) :
    Cost l w (length y w m L) u := by
  have hr : ∀ᶠ s in l, length y w m L s ≤ L * (m * window w s) := by
    filter_upwards [hw.pos] with s hs
    apply mul_le_mul_of_nonneg_left _ hL.le
    have h := log_le_log (pow_pos hs m) (show w s ^ m ≤
      scale (fun t => y t 0) w m s from le_add_of_nonneg_left (norm_nonneg _))
    rw [log_pow] at h
    unfold window
    linarith only [h,(Nat.one_le_cast (α := ℝ)).mpr hm]
  refine Cost.of_growth hw hγ hC ?_ ?_
  · filter_upwards [hr,hw.large] with s hs ht
    apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*γ)).trans
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_of_le_one_left (zero_le_one.trans ht) hγ'
  filter_upwards [hr,hu] with s hs ht j hj
  exact ht j (hj.trans hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare
end
