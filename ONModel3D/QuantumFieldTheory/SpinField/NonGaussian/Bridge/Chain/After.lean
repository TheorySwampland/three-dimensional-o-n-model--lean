module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Harm

/-! The mean damage after one more complete bridge from any vertex. It is small once the damage of the residual graph and the shortage of the full graph are small, without an intact region around the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain

open MeasureTheory
open Sector Projection
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q : I → ℝ} {D : Finset I} {m t T : ℝ}

theorem outer_loss_nonneg (hq : 0 ≤ q) (a : I) (D : Finset I) :
    0 ≤ outer g q a D fun r => mag g q D - mag g r D :=
  Finset.sum_nonneg fun b _ => integral_nonneg_of_ae
    ((Marked.law_bound g a b hq).mono fun _ ht => sub_nonneg.mpr (mag_mono g ht.2 D))

/-- The shortage of the residual graph is paid by the shortage of the full graph and the damage. -/
theorem shortage_harm (hq : 0 ≤ q) (hQ : q ≤ 1) (hm : 0 < m) (D : Finset I) :
    shortage g (flat D) q ≤ shortage g (flat D) 1 + mag g 1 D * harm g D D m q := by
  have h₀ := mag_nonneg g q D
  have h₁ := mag_mono g hQ D
  have hd := damage_nonneg g hq hQ hm D D
  have hf := family_mono g (flat_nonneg D) 2 hQ
  have hp : family g (flat D) 2 1 - family g (flat D) 2 q ≤ mag g 1 D * harm g D D m q := by
    rcases (h₀.trans h₁).eq_or_lt with hz | hz
    · have hs := shortage_nonneg g (flat_nonneg D) 1
      have hn := family_nonneg g (flat_nonneg D) 2 q
      rw [shortage,variance_flat,← hz] at hs
      rw [← hz,zero_mul]
      linarith only [hs,hn]
    · rw [harm,mul_add,mul_div_cancel₀ _ hz.ne']
      exact le_add_of_nonneg_left (mul_nonneg hz.le hd)
  rw [shortage,shortage,variance_flat,variance_flat]
  linarith only [hp,pow_le_pow_left₀ h₀ h₁ 2]

theorem harm_after (hq : 0 ≤ q) (hQ : q ≤ 1) (hm : 0 < m) (ht : 0 < t) (D : Finset I)
    (hT : timeMoment g q D D m 2 ≤ T) (a : I) :
    outer g q a D (harm g D D m) ≤ (harm g D D m q +
      (3+t)*(2*Real.sqrt (shortage g (flat D) 1 + mag g 1 D * harm g D D m q)) + T/t) * row g q a D := by
  have hr := row_nonneg g q a D
  have hc₁ : Continuous fun r => mag g q D - mag g r D := continuous_const.sub (continuous_mag g D)
  have hc₂ : Continuous fun r => (probe g q D D - probe g r D D)/m :=
    (continuous_const.sub (continuous_probe g D D)).div_const _
  have hc₃ : Continuous fun r => (family g (flat D) 2 q - family g (flat D) 2 r)/mag g 1 D :=
    (continuous_const.sub (continuous_family g (flat D) 2)).div_const _
  have he : harm g D D m = fun r => (harm g D D m q + (mag g q D - mag g r D)) +
      ((probe g q D D - probe g r D D)/m +
        (family g (flat D) 2 q - family g (flat D) 2 r)/mag g 1 D) := by
    funext r
    simp only [harm,damage]
    ring
  have hs : outer g q a D (harm g D D m) = row g q a D * harm g D D m q +
      outer g q a D (fun r => mag g q D - mag g r D) +
      (outer g q a D (fun r => probe g q D D - probe g r D D)/m +
        outer g q a D (fun r => family g (flat D) 2 q - family g (flat D) 2 r)/mag g 1 D) := by
    conv_lhs => rw [he]
    rw [outer_add g hq a D (F := fun r => harm g D D m q + (mag g q D - mag g r D))
        (H := fun r => (probe g q D D - probe g r D D)/m +
          (family g (flat D) 2 q - family g (flat D) 2 r)/mag g 1 D) (continuous_const.add hc₁) (hc₂.add hc₃),
      outer_add g hq a D (F := fun _ => harm g D D m q) (H := fun r => mag g q D - mag g r D)
        continuous_const hc₁,
      outer_add g hq a D (F := fun r => (probe g q D D - probe g r D D)/m)
        (H := fun r => (family g (flat D) 2 q - family g (flat D) 2 r)/mag g 1 D) hc₂ hc₃,
      outer_const g hq,outer_div,outer_div]
  have hl := outer_loss_nonneg g hq a D
  have h₁ : outer g q a D (fun r => mag g q D - mag g r D) ≤
      2*Real.sqrt (shortage g (flat D) 1 + mag g 1 D * harm g D D m q) * row g q a D :=
    (weak_flat g hq a D).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (shortage_harm g hq hQ hm D)) zero_le_two) hr)
  have h₂ : outer g q a D (fun r => probe g q D D - probe g r D D)/m ≤
      t * outer g q a D (fun r => mag g q D - mag g r D) + row g q a D / t * T := by
    refine (cutoff g hq hQ a D D hm ht 1).trans ?_
    rw [pow_one]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hT (by positivity)) _
  have h₃ : outer g q a D (fun r => family g (flat D) 2 q - family g (flat D) 2 r)/mag g 1 D ≤
      2 * outer g q a D (fun r => mag g q D - mag g r D) := by
    refine div_le_of_le_mul₀ (mag_nonneg g 1 D) (by positivity) ((weak_pair_flat g hq a D).trans ?_)
    have := mul_le_mul_of_nonneg_right (mag_mono g hQ D) hl
    linarith only [this]
  rw [hs]
  have h₄ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 3+t by positivity)
  have h₅ : row g q a D / t * T = T/t * row g q a D := by ring
  linarith only [h₂,h₃,h₄,h₅]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
end
