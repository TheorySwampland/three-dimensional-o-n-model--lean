module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Switch.Tail

/-! A one-step scalar estimate keeps the previous error with coefficient one, even if a base density vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Switch

open Finset WordJet
open Magnetic.Word.Cross (Push)
open scoped Classical

variable {Y I J Ω : Type} [Fintype Y] [Fintype I] [Fintype J] [Fintype Ω]
    {δ T K : ℝ} {d : ℕ}

theorem split (d : ℕ) (u v w a b c f : ℝ) (hu : 0 ≤ u) :
    |u*f-w*a| ≤ 2*(u*|f*b-a*c| + |(u-v)*(a*c)| + |a*(v*c-w*b)|) +
      (loss d b * |u*f| + loss d b * |w*a|) := by
  refine (divide d (u*f-w*a) b).trans (add_le_add
    (mul_le_mul_of_nonneg_left ?_ zero_le_two) ?_)
  · rw [show (u*f-w*a)*b = u*(f*b-a*c)+(u-v)*(a*c)+a*(v*c-w*b) by ring]
    refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans ?_) le_rfl)
    rw [abs_mul u,abs_of_nonneg hu]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) (loss_nonneg ..)

set_option maxHeartbeats 650000 in
theorem replacement {u v w a b c f : Ω → ℝ} (ht : 0 < T)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) (hw : ∀ x, 0 ≤ w x)
    (hd : ∑ x, u x*|f x*b x-a x*c x| ≤ δ)
    (he : ∑ x, |u x-v x| ≤ δ)
    (hl : ∑ x, |v x*c x-w x*b x| ≤ δ+δ)
    (hf : size u f 2 ≤ K)
    (ha : size u a 4 ≤ K) (ha' : size v a 4 ≤ K)
    (ha₁ : size w a 2 ≤ K) (ha₂ : size w a 4 ≤ K)
    (hc : size u c 4 ≤ K) (hc₁ : size v c 2 ≤ K) (hc₂ : size v c 4 ≤ K)
    (hb : size w b 2 ≤ K)
    (h₁ : ∑ x, u x * loss d (b x)^2 ≤ δ)
    (h₂ : ∑ x, w x * loss d (b x)^2 ≤ δ) :
    ∑ x, |u x*f x-w x*a x| ≤
      2*(δ+(T*δ+T⁻¹*(4*K))+(T*(δ+δ)+T⁻¹*(4*K))) + (T⁻¹*K+T*δ+(T⁻¹*K+T*δ)) := by
  refine le_trans (sum_le_sum fun x _ => split d _ (v x) _ _ (b x) (c x) _ (hu x)) ?_
  simp only [sum_add_distrib,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hd
    (mixed_error ht hu hv he ha hc ha' hc₂)) (weighted_error ht hv hw hl ha' hc₁ ha₂ hb))
    zero_le_two) (add_le_add (tail ht hu hf h₁) (tail ht hw ha₁ h₂))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Switch
end
