module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Coin.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Coin.Linear
import Mathlib.Tactic.Ring

/-! The global first derivative bound does not grow with the frequency
or number of private coins. The local error uses their mean displacement. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Coin

open UniqueCFT.Report (Law)
open Recovery.Letter
open Recovery.Letter.Harmonic (rule trial estimate)

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    {T : (I → ℝ) → Law A} {f : (I → ℝ) → ℝ} {n : ℕ} {s L d : ℝ}

omit [DecidableEq I] in
private theorem variation (hf : Differentiable ℝ f) (hb : ∀ z, ‖fderiv ℝ f z‖ ≤ L)
    (x y : I → ℝ) : |f x - f y| ≤ L * ‖x-y‖ := by
  rw [← Real.norm_eq_abs]
  exact (convex_univ (𝕜 := ℝ) (E := I → ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf z) (fun z _ => hb z) (Set.mem_univ y) (Set.mem_univ x)

theorem value_error (hf : Differentiable ℝ f) (hb : ∀ z, ‖fderiv ℝ f z‖ ≤ L)
    (x : I → ℝ) (n : ℕ) (s : ℝ) :
    |(trial n s x).mean (fun y => f (estimate s y)) - f x| ≤
      L * (trial n s x).mean (fun y => ‖estimate s y - x‖) := by
  let p := trial n s x
  have h := (p.abs_mean_le (fun y => f (estimate s y) - f x)).trans
    (p.mean_mono fun y => variation hf hb (estimate s y) x)
  rwa [Law.mean_sub,Law.mean_const,Law.mean_const_mul] at h

private theorem mean_bound (hs : 0 < s) (hf : Differentiable ℝ f)
    (hb : ∀ z, ‖fderiv ℝ f z‖ ≤ L) (x : I → ℝ) (j : Fin n × I) :
    |(trial n s x).mean (slope f s j)| ≤ L := by
  refine (trial n s x).abs_mean_bound fun y => ?_
  have hp := gap_pos (Fin.pos j.1) hs
  rw [slope,abs_div,abs_of_pos hp,div_le_iff₀ hp,← force_distance s j y hs]
  exact variation hf hb _ _

theorem derivative_bound (hn : 0 < n) (hs : 0 < s) (hL : 0 ≤ L)
    (h : ∀ a, Differentiable ℝ (fun x => (T x).mass a) ∧
      ∀ x, ‖fderiv ℝ (fun z => (T z).mass a) x‖ ≤ L) (a : A) (x : I → ℝ) :
    ‖fderiv ℝ (fun z => (rule T n s z).mass a) x‖ ≤ Fintype.card I * L := by
  have he := norm_estimate hn hL 0 _ _ (direction T hn hs a x)
  rw [sub_zero] at he
  refine he fun j => ?_
  rw [zero_apply,sub_zero,column,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
    (mean_bound hs (h a).1 (h a).2 x j)

private theorem slope_error (h : Noise.Control f L) (hs : 0 < s) (x : I → ℝ)
    (j : Fin n × I) (y : Fin n → I → Bool) :
    |slope f s j y - fderiv ℝ f x (Pi.single j.2 1)| ≤
      L * (gap n s + ‖estimate s y - x‖) := by
  have hu (b : Bool) : ‖force s j y b - x‖ ≤ gap n s + ‖estimate s y - x‖ := by
    have ht := dist_triangle (force s j y b) (estimate s y) x
    simp only [dist_eq_norm] at ht
    exact ht.trans (add_le_add_left (force_le hs j y b) _)
  have hc := h.secant x (hu true) (hu false)
  rw [sub_sub_sub_cancel_right,force_distance s j y hs] at hc
  have hp := gap_pos (Fin.pos j.1) hs
  have he : slope f s j y - fderiv ℝ f x (Pi.single j.2 1) =
      (Noise.error f x (force s j y true - x) - Noise.error f x (force s j y false - x)) /
        gap n s := by
    rw [eq_div_iff hp.ne',sub_mul,slope,div_mul_cancel₀ _ hp.ne',
      mul_comm _ (gap n s),← smul_eq_mul,← map_smul,← force_diff]
    have ha (z : I → ℝ) : x+(z-x) = z := (add_comm ..).trans (sub_add_cancel ..)
    simp only [Noise.error,ha,map_sub]
    ring
  rwa [he,abs_div,abs_of_pos hp,div_le_iff₀ hp]

theorem column_error (h : Noise.Control f L) (hb : ∀ z, ‖fderiv ℝ f z‖ ≤ L)
    (hs : 0 < s) (hg : gap n s ≤ d) (x : I → ℝ)
    (hm : (trial n s x).mean (fun y => ‖estimate s y - x‖) ≤ Fintype.card I * d)
    (hc : ∀ i, |Real.cos (s*x i)-1| ≤ d) (j : Fin n × I) :
    |column f s x j - fderiv ℝ f x (Pi.single j.2 1)| ≤ (Fintype.card I + 2:ℝ) * L * d := by
  let p := trial n s x
  let u := fderiv ℝ f x (Pi.single j.2 1)
  have h₁ : |column f s x j - p.mean (slope f s j)| ≤ d * L := by
    rw [column,← sub_one_mul,abs_mul]
    exact mul_le_mul (hc j.2) (mean_bound hs h.diff hb x j) (abs_nonneg _)
      ((abs_nonneg _).trans (hc j.2))
  have h₂ := (p.abs_mean_le (fun y => slope f s j y - u)).trans
    (p.mean_mono fun y => slope_error h hs x j y)
  rw [Law.mean_sub,Law.mean_const,Law.mean_const_mul,Law.mean_add,Law.mean_const] at h₂
  refine (abs_sub_le _ (p.mean (slope f s j)) _).trans ?_
  exact (add_le_add h₁ (h₂.trans (mul_le_mul_of_nonneg_left (add_le_add hg hm) h.nonneg))).trans_eq
    (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Coin
