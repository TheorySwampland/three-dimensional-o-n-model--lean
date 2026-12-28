module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Density
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Noise

/-! Uniform L¹ continuity of the Gaussian observations as the local
magnetic vector changes. The bound depends only on the number of
rows and applies without bounding the original magnetic vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Quantize.Shift

open MeasureTheory StatisticalMechanics.FixedCenter.Five
open Stress.Fixed.Construction.Mesh
open Grid.Difference

variable {I : Type} [Fintype I]
local notation "V" => (I × Fin 2 → ℝ)

private def allowance (x y : V) := ∑ i, (1 + (y i - x i)^2)

private theorem nonneg (x y : V) : 0 ≤ Heat.pdf 1 x y * allowance x y :=
  mul_nonneg (Heat.pdf_nonneg ..) (Finset.sum_nonneg fun _ _ => by positivity)

private theorem allowance_mean (x : V) :
    Integrable (fun y => Heat.pdf 1 x y * allowance x y) volume ∧
    (∫ y, Heat.pdf 1 x y * allowance x y) = (Fintype.card (I × Fin 2) : ℝ) * 2 := by
  have hm : Measurable (allowance x) := Finset.measurable_sum _ fun _ _ =>
    measurable_const.add (((measurable_pi_apply _).sub measurable_const).pow_const _)
  have hi (i : I × Fin 2) (_ : i ∈ Finset.univ) :
      Integrable (fun g : V => 1 + (g i)^2) (Grid.noise I) :=
    (integrable_const _).add (Heat.integrable_noise_sq i)
  have he (g : V) : allowance x (x + g) = ∑ i, (1 + (g i)^2) := by
    simp [allowance]
  have hu : Integrable (fun g => allowance x (x + g)) (Grid.noise I) := by
    simp_rw [he]
    exact integrable_finsetSum _ hi
  refine (integrate_pdf x hm hu).imp_right fun h => h.trans ?_
  simp_rw [he]
  rw [integral_finsetSum _ hi]
  have hj (i : I × Fin 2) : (∫ g : V, 1 + (g i)^2 ∂Grid.noise I) = 2 := by
    change (∫ g : V, 1 + (g i)^2 ∂Heat.noise (I × Fin 2)) = 2
    rw [integral_add (integrable_const _) (Heat.integrable_noise_sq _),
      Heat.integral_noise_sq,integral_const,probReal_univ,one_smul,one_add_one_eq_two]
  simp only [hj,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

private theorem difference {ℓ : ℝ} (hℓ : 1 ≤ ℓ) {x z : V} (hd : ℓ * ‖z-x‖ ≤ 1) (y : V) :
    ℓ * (Heat.pdf 1 x y - Heat.pdf 1 z y) ≤ Heat.pdf 1 x y * allowance x y := by
  refine (pdf_sub hℓ x z y).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => add_le_add ?_ le_rfl) (Heat.pdf_nonneg ..))
  have hh : |step ℓ x z i| ≤ 1 := by
    rw [step,abs_mul,abs_of_pos (zero_lt_one.trans_le hℓ)]
    exact (mul_le_mul_of_nonneg_left (show |z i - x i| ≤ ‖z-x‖ by
      simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (z-x) i)
        (zero_le_one.trans hℓ)).trans hd
  exact (sq_abs _).symm.le.trans (pow_le_one₀ (abs_nonneg _) hh)

private theorem pdf (x : V) :
    Integrable (Heat.pdf 1 x) volume ∧ (∫ y, Heat.pdf 1 x y) = 1 := by
  simpa using integrate_pdf (f := fun _ => 1) x measurable_const (integrable_const _)

def constant (I : Type) [Fintype I] : ℝ := 4 * (Fintype.card (I × Fin 2) + (1:ℝ))

theorem constant_pos (I : Type) [Fintype I] : 0 < constant I := by unfold constant; positivity

theorem bound (x z : V) :
    (∫ y, |Heat.pdf 1 x y - Heat.pdf 1 z y|) ≤ constant I * ‖z - x‖ := by
  have hi : Integrable (fun y => |Heat.pdf 1 x y - Heat.pdf 1 z y|) volume :=
    ((pdf x).1.sub (pdf z).1).abs
  by_cases h : 1 ≤ ‖z-x‖
  · refine (integral_mono hi ((pdf x).1.add (pdf z).1) (fun y =>
      (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg (Heat.pdf_nonneg ..),abs_of_nonneg (Heat.pdf_nonneg ..)]; rfl))).trans ?_
    rw [integral_add' (pdf x).1 (pdf z).1,(pdf x).2,(pdf z).2]
    refine le_trans ?_ (le_mul_of_one_le_right (constant_pos I).le h)
    unfold constant
    linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card (I × Fin 2))]
  by_cases he : z = x
  · simp [he]
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  let ℓ := ‖z-x‖⁻¹
  have hl : 1 ≤ ℓ := (one_le_inv₀ hp).mpr (not_le.mp h).le
  have hd : ℓ * ‖z-x‖ ≤ 1 := (inv_mul_cancel₀ hp.ne').le
  have hd' : ℓ * ‖x-z‖ ≤ 1 := by rwa [norm_sub_rev x z]
  have hx := allowance_mean x
  have hz := allowance_mean z
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hl)
  rw [← integral_const_mul]
  refine (integral_mono (hi.const_mul ℓ) (hx.1.add hz.1) ?_).trans ?_
  · intro y
    change ℓ * |Heat.pdf 1 x y - Heat.pdf 1 z y| ≤
      Heat.pdf 1 x y * allowance x y + Heat.pdf 1 z y * allowance z y
    rw [← abs_of_pos (zero_lt_one.trans_le hl),← abs_mul]
    refine abs_le.mpr ⟨?_,?_⟩
    · exact neg_le.mp (by
        rw [← mul_neg,neg_sub]
        exact (difference hl hd' y).trans (le_add_of_nonneg_left (nonneg x y)))
    exact (difference hl hd y).trans (le_add_of_nonneg_right (nonneg z y))
  rw [integral_add' hx.1 hz.1,hx.2,hz.2,mul_left_comm ℓ,show ℓ * ‖z-x‖ = 1 from
    inv_mul_cancel₀ hp.ne',mul_one]
  unfold constant
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Quantize.Shift
end
