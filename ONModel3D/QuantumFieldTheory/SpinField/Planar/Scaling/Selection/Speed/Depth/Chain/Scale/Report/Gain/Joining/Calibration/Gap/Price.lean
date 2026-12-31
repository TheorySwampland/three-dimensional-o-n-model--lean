module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Collect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Budget

/-! The price of designating one child is absorbed in the geometric
constant per active site. No power of the volume is lost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Bundle

open Finset
open Letter.Period.Magnetic.Packing (Grid chargeSet budget rate grid_total)
open Letter.Period.Magnetic.Report (Active Mode Fourier site chargeSet_pos charge_mul sum_assign zone)
open scoped Classical

variable {A E Θ : Type} [Fintype A] [Fintype Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m r : ℕ} {t Δ C D α z : ℝ} {b : Bundle A E m r t} {P : Fourier m A Θ Δ C}

def Priced (b : Bundle A E m r t) (P : Fourier m A Θ Δ C)
    (d : Children A E m) (D α z : ℝ) :=
  ∀ θ (s : Active m t) (j : Fin s.val.card → Mode A) (i : Grid m), i ∈ s.val →
    (∏ k, ‖P.z θ (site s.val k) (j k)‖) * ‖(b.sweep s j i).output (d i)‖ ≤
      z * chargeSet D α s.val

variable {d : Children A E m} (h : b.Priced P d D α z) (hD : 0 < D) (hz : 0 ≤ z)
    (a : A) (θ : Θ) (s : Active m t) (j : Fin s.val.card → Mode A)

include h

theorem price_child (i : Grid m) (hi : i ∈ s.val) :
    ‖P.coefficient a θ s.val j • (b.sweep s j i).output (d i)‖ ≤
      ‖P.amp a θ‖ * (z * chargeSet D α s.val) := by
  rw [norm_smul,Fourier.coefficient,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (norm_nonneg _)).trans ?_
  rw [norm_mul,norm_prod,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h θ s j i hi) (norm_nonneg _)

include hD hz

theorem price_set :
    ‖∑ i, P.coefficient a θ s.val j • (b.sweep s j i).output (d i)‖ ≤
      ‖P.amp a θ‖ * (z * chargeSet (2*D) α s.val) := by
  have he : ∑ i, P.coefficient a θ s.val j • (b.sweep s j i).output (d i) =
      ∑ i ∈ s.val, P.coefficient a θ s.val j • (b.sweep s j i).output (d i) := by
    symm
    refine sum_subset (subset_univ _) fun i _ hi => ?_
    rw [b.silent_output s j hi,_root_.zero_apply,smul_zero]
  rw [he]
  refine (norm_sum_le _ _).trans ((sum_le_sum (price_child h a θ s j)).trans ?_)
  have hc : (s.val.card:ℝ) ≤ 2^s.val.card := by exact_mod_cast s.val.card.lt_two_pow_self.le
  have hp := chargeSet_pos (α := α) hD s.val
  rw [sum_const,nsmul_eq_mul,charge_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

theorem price_mode :
    ‖∑ j, ∑ i, P.coefficient a θ s.val j • (b.sweep s j i).output (d i)‖ ≤
      ‖P.amp a θ‖ * (z * chargeSet (Fintype.card (Mode A) * (2*D)) α s.val) :=
  (norm_sum_le _ _).trans ((sum_le_sum fun j _ => price_set h hD hz a θ s j).trans_eq
    (sum_assign _ _ _ _ _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Bundle
end
