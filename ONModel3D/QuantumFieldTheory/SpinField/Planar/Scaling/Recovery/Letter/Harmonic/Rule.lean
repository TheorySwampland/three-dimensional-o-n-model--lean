module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Harmonic.Trial

/-! Replacing a Lipschitz letter table by a finite mixture of
sine probabilities. The pointwise error grows at most linearly,
so a uniform first moment suffices on the whole reference family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Harmonic

open UniqueCFT.Report (Law)

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    {n : ℕ} {t d C ε : ℝ} (R : (I → ℝ) → Law A)

def rule (n : ℕ) (t : ℝ) (x : I → ℝ) : Law A :=
  (trial n t x).bind fun y => R (estimate t y)

theorem compact (hC : 0 ≤ C)
    (hR : ∀ x y, ∑ a, |(R x).mass a - (R y).mass a| ≤ C * ‖y-x‖)
    (x : I → ℝ) (h : ∀ i, (trial n t x).mean (fun y => |estimate t y i - x i|) ≤ d) :
    ∑ a, |(rule R n t x).mass a - (R x).mass a| ≤ C * (Fintype.card I * d) := by
  let p := trial n t x
  let g (a : A) (y : Fin n → I → Bool) := |(R x).mass a - (R (estimate t y)).mass a|
  have he (a : A) : |(rule R n t x).mass a - (R x).mass a| ≤ p.mean (g a) := by
    rw [abs_sub_comm,rule,Law.bind_mass]
    refine le_of_eq_of_le ?_ (p.abs_mean_le
      (fun y => (R x).mass a - (R (estimate t y)).mass a))
    rw [Law.mean_sub,Law.mean_const]
  refine (Finset.sum_le_sum fun a _ => he a).trans ?_
  rw [← Law.mean_sum]
  refine (p.mean_mono (g := fun y => C * ∑ i, |estimate t y i - x i|) (fun y =>
    (hR x (estimate t y)).trans (mul_le_mul_of_nonneg_left ?_ hC))).trans ?_
  · refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr fun i => ?_
    rw [Pi.sub_apply,Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun j => |estimate t y j - x j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  rw [Law.mean_const_mul,Law.mean_sum]
  refine mul_le_mul_of_nonneg_left ?_ hC
  exact (Finset.sum_le_card_nsmul _ _ d (fun i _ => h i)).trans_eq
    (by rw [Finset.card_univ,nsmul_eq_mul])

theorem approximate (hC : 0 ≤ C)
    (hR : ∀ x y, ∑ a, |(R x).mass a - (R y).mass a| ≤ C * ‖y-x‖)
    (hε : 0 < ε) :
    ∃ (n : ℕ) (t : ℝ), 0 < n ∧ 0 < t ∧ ∀ x,
      ∑ a, |(rule R n t x).mass a - (R x).mass a| ≤ ε * (1 + ‖x‖) := by
  let D := C * Fintype.card I + 1
  have hp : 0 < D := by unfold D; positivity
  obtain ⟨n,t,hn,ht,h⟩ := accuracy (show 0 < 2/ε by positivity) (div_pos hε hp)
  refine ⟨n,t,hn,ht,fun x => ?_⟩
  rcases le_total ‖x‖ (2/ε) with hx|hx
  · refine (compact R hC hR x (h x hx)).trans ?_
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (show C * Fintype.card I ≤ D from
      le_add_of_nonneg_right zero_le_one) (div_pos hε hp).le).trans ?_
    rw [mul_div_cancel₀ _ hp.ne']
    exact le_mul_of_one_le_right hε.le (le_add_of_nonneg_right (norm_nonneg _))
  have he (a : A) : |(rule R n t x).mass a - (R x).mass a| ≤
      (rule R n t x).mass a + (R x).mass a := by
    simpa only [abs_of_pos ((rule R n t x).positive a),abs_of_pos ((R x).positive a)]
      using abs_sub ((rule R n t x).mass a) ((R x).mass a)
  refine (Finset.sum_le_sum fun a _ => he a).trans ?_
  rw [Finset.sum_add_distrib,Law.total,Law.total,one_add_one_eq_two]
  linarith only [(div_le_iff₀ hε).mp hx,hε]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Harmonic
end
