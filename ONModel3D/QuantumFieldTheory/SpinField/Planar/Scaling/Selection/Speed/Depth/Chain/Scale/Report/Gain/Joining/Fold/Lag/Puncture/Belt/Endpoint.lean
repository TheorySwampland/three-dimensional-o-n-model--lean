module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Belt.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Belt.Domain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Convert both pointwise power gains into an exponential in the fixed observation window. Near the central lattice site the reference radius must still cover one cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Belt

open Critical Finset Real WordJet

variable {L j n M k d : ℕ} {α σ W E R : ℝ} {v : Site}

theorem factor (ha : 0 < α) (hW : 0 ≤ W) (hσ : E+((M:ℝ)+3) ≤ σ*α)
    {z : ℝ} (hz : 0 ≤ z) (he : z ≤ exp (-σ*W)) (v : Site) :
    exp (E*W)*weight v*z^α ≤ exp (-((M:ℝ)+3)*W)*weight v := by
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (weight_nonneg v)
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow hz he ha.le) (exp_pos _).le).trans ?_
  rw [rpow_def_of_pos (exp_pos _),log_exp,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hσ hW]

theorem close (hn : (n:ℝ) ≤ exp (L*(j:ℝ))) (hj : ((M:ℝ)+3)*W ≤ j)
    (ha : 0 < α) (hW : 0 ≤ W) (hσ : E+((M:ℝ)+3) ≤ σ*α)
    (hd : 1 ≤ d*exp (-σ*W)) (hs : offsets d (exp (-σ*W)) ⊆ box n)
    (f : Site → Direction)
    (hf : ∀ v : Site, ‖v‖ ≤ exp (L*(j:ℝ)) → ‖v‖ ≤ d*exp (-σ*W) →
      testNorm k 1 (f v) ≤ exp (E*W) * weight v * (max ‖v‖ 1/d)^α +
        exp (-((3*L+1:ℕ):ℝ)*j)) :
    testNorm k 1 (∑ v ∈ offsets d (exp (-σ*W)), f v) ≤ cost M L W j := by
  refine pay hn hs hj f fun v hv => ?_
  have hu := (mem_offsets (exp_pos _).le).mp hv
  have hp : 0 < (d:ℝ) := pos_of_mul_pos_left (zero_lt_one.trans_le hd) (exp_pos _).le
  refine (hf v ((mem_box_norm.mp (hs hv)).trans hn) hu).trans (add_le_add ?_ le_rfl)
  exact factor ha hW hσ (by positivity) ((div_le_iff₀' hp).mpr (max_le hu hd)) v

theorem remote (hn : (n:ℝ) ≤ exp (L*(j:ℝ))) (hj : ((M:ℝ)+3)*W ≤ j)
    (ha : 0 < α) (hW : 0 ≤ W) (hσ : E+((M:ℝ)+3) ≤ σ*α)
    (hR : 0 ≤ R) (hs : 1 ≤ R*exp (σ*W))
    (f : Site → Direction)
    (hf : ∀ v : Site, R*exp (σ*W) ≤ ‖v‖ → ‖v‖ ≤ exp (L*(j:ℝ)) →
      testNorm k 1 (f v) ≤ exp (E*W)*(‖v‖^3)⁻¹ * (R/‖v‖)^α +
        exp (-((3*L+1:ℕ):ℝ)*j)) :
    testNorm k 1 (∑ v ∈ box n \ box ⌊R*exp (σ*W)⌋₊, f v) ≤ cost M L W j := by
  refine pay hn sdiff_subset hj f fun v hv => ?_
  obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
  have hu := (lt_of_not_ge (mt (mem_floor (zero_le_one.trans hs)).mpr hv')).le
  have hv₁ := hs.trans hu
  have he : R/‖v‖ ≤ exp (-σ*W) := by
    rw [neg_mul,exp_neg,← one_div,div_le_div_iff₀ (zero_lt_one.trans_le hv₁) (exp_pos _),one_mul]
    exact hu
  have hf' := hf v hu ((mem_box_norm.mp hv).trans hn)
  rw [show (‖v‖^3)⁻¹ = weight v by rw [weight,max_eq_left hv₁]] at hf'
  exact hf'.trans (add_le_add (factor ha hW hσ (by positivity) he v) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Belt
end
