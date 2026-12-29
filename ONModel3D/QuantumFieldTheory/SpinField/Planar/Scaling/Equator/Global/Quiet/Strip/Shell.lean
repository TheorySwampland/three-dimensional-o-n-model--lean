module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Strip.Frame
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The quadratic width near either end gives a linear test parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Strip

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder

variable {S : Finset Sweep.Site → ℝ} {M X α C δ : ℝ} {f g : ℝ → ℝ}

theorem shells (hs : StripEntropy S M) (he : ExteriorMonotone S)
    (h : Estimate S .curved α) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ {X a d : ℝ} {f g : ℝ → ℝ},
      0 < X → Smooth X f → Smooth X g → (∀ x ∈ Icc 0 X, f x ≤ g x) →
      (∀ x ∈ Icc 0 X, g x-f x ≤ δ/X * min x (X-x)^2) →
      0 < d → 4*d ≤ X → (a = d ∨ a+2*d = X) →
      bill S X f g a (a+d) ≤ C * (4*δ*d/X)^α := by
  obtain ⟨p₀,C,hp₀,hC,hc⟩ := h 10000 (1/32) (by norm_num) (by norm_num)
  let δ := min p₀ (1/2)
  have hδ : 0 < δ := lt_min hp₀ (by norm_num)
  refine ⟨δ,C,hδ,hC,?_⟩
  intro X a d f g hX hf hg ho ht hd hdX he'
  have hp : Patch X a d := by
    refine ⟨hd,?_,?_⟩ <;> rcases he' with h₁ | h₁ <;> linarith only [h₁,hd,hdX]
  have hsmall : 4*δ*d/X ≤ δ := by
    rw [div_le_iff₀ hX]
    linarith only [mul_le_mul_of_nonneg_left hdX hδ.le]
  have hthin : ∀ x ∈ Icc a (a+d), g x-f x ≤ 4*δ*d/X*d := by
    intro x hx
    have hx' : x ∈ Icc 0 X := by
      constructor <;> linarith only [hx.1,hx.2,hp.left,hp.right,hd]
    have hmin : min x (X-x) ≤ 2*d := by
      rcases he' with he' | he'
      · exact (min_le_left ..).trans (by linarith only [hx.2,he'])
      exact (min_le_right ..).trans (by linarith only [hx.1,he'])
    have hz : 0 ≤ min x (X-x) := le_min hx'.1 (sub_nonneg.mpr hx'.2)
    refine (ht _ hx').trans ((mul_le_mul_of_nonneg_left (sq_le_sq₀ hz (by positivity) |>.mpr hmin)
      (div_nonneg hδ.le hX.le)).trans_eq ?_)
    ring
  exact (hp.localize_fee hs.submod he hX hf hg ho hthin (hsmall.trans (min_le_right ..))).trans
    (hc ⟨by positivity,hsmall.trans (min_le_left ..)⟩
      (hp.frame hf hg ho (fun x hx => (hthin x hx).trans
        (by linarith only [mul_le_mul_of_nonneg_right (hsmall.trans (min_le_right ..)) hd.le])))
      (isCut hf.measurable hg.measurable a) (test hX hf hg hthin))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Strip
end
