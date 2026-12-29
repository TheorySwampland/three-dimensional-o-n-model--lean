module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Noise.Compare
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Compare a forced private letter to its average. The linear term
uses the common expected input, and the remainder costs one letter
amplitude times the mean size of the centered private fluctuation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private

open Recovery.Letter
open UniqueCFT.Report (Law)

theorem slot {I A E : Type} [Fintype I] [Fintype A] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {L b : ℝ} (p : I → Law A) (X : I → A → E) (h : Noise.Control f L)
    (hb : 0 ≤ b) (hx : ∀ i a, ‖X i a‖ ≤ b) (i : I) (a : A) :
    |(Law.array p).mean (fun y => f (Noise.input X (Function.update y i a))) -
      (Law.array p).mean (fun y => f (Noise.input X y)) -
      fderiv ℝ f (Noise.expected p X) (X i a - Noise.center (p i) (X i))| ≤
      2*L*b*(Noise.size p X + 2*b) := by
  let δ (y : I → A) := X i a - X i (y i)
  let u := Noise.expected p X
  let D := fderiv ℝ f u
  let G (y : I → A) := f (Noise.input X (Function.update y i a)) - f (Noise.input X y) - D (δ y)
  have hinput (y : I → A) :
      Noise.input X (Function.update y i a) = Noise.input X y + δ y := by
    have hsplit (v : I → A) : Noise.input X v =
        (∑ j ∈ Finset.univ.erase i, X j (v j)) + X i (v i) :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
    have hrest : (∑ j ∈ Finset.univ.erase i, X j ((Function.update y i a) j)) =
        ∑ j ∈ Finset.univ.erase i, X j (y j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hsplit (Function.update y i a),hsplit y,hrest,Function.update_self]
    dsimp only [δ]
    abel
  have hG (y : I → A) : |G y| ≤ 2*L*b*(‖Noise.noise p X y‖ + 2*b) := by
    let x := Noise.input X y
    have hδ : ‖δ y‖ ≤ 2*b := by
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hx i a) (hx i (y i)))
    have hxu : x-u = Noise.noise p X y := by
      dsimp only [x,u]
      rw [← Noise.centered p X y,add_sub_cancel_left]
    have hl : |(fderiv ℝ f x - D) (δ y)| ≤ L*‖Noise.noise p X y‖*(2*b) := by
      rw [← Real.norm_eq_abs]
      have hd := h.slope x u
      rw [hxu] at hd
      exact ((fderiv ℝ f x - D).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left hδ (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hd (mul_nonneg zero_le_two hb)))
    have he : G y = Noise.error f x (δ y) + (fderiv ℝ f x - D) (δ y) := by
      dsimp only [G,x]
      rw [hinput,Noise.error,sub_apply]
      ring
    rw [he]
    exact (abs_add_le _ _).trans
      ((add_le_add (h.error_le x hδ) hl).trans_eq (by ring))
  have hm (U : A → ℝ) :
      (Law.array p).mean (fun y => U (y i)) = (p i).mean U := by
    simpa only [Function.update_eq_self,Function.update_self,Law.mean_const] using
      Noise.exchange p i (p i) (fun y => U (y i))
  have hlin : (Law.array p).mean (fun y => D (δ y)) =
      D (X i a - Noise.center (p i) (X i)) := by
    rw [hm (fun a' => D (X i a - X i a'))]
    simp only [map_sub,Law.mean_sub,Law.mean_const]
    simp only [Noise.center,map_sum,map_smul,smul_eq_mul,Law.mean]
  have hmean := ((Law.array p).abs_mean_le G).trans ((Law.array p).mean_mono hG)
  dsimp only [G] at hmean
  rw [Law.mean_sub,Law.mean_sub,hlin,Law.mean_const_mul,Law.mean_add,Law.mean_const] at hmean
  exact hmean

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private
end
