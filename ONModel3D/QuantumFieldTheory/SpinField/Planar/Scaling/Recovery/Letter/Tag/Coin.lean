module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Change.Array
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! A pair of independent signed letters with exact conditional
sine means. The gain controls the distance to two fair coins at
every possible magnetic reading, without a moment bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag

open UniqueCFT.Report (Law)

abbrev Bits := Fin 2 → Bool

def sign (b : Bool) : ℝ := if b then 1 else -1

theorem abs_sign (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]

structure Gain where
  val : ℝ
  pos : 0 < val
  lt : val < 1/2

namespace Gain

variable (e : Gain)

theorem signal_le (x : ℝ) : |e.val * Real.sin x| ≤ e.val := by
  rw [abs_mul,abs_of_pos e.pos]
  exact mul_le_of_le_one_right e.pos.le (Real.abs_sin_le_one _)

theorem mass_le (x : ℝ) (b : Bool) :
    (1:ℝ)/4 ≤ (1 + sign b * (e.val * Real.sin x)) / 2 := by
  have h : |sign b * (e.val * Real.sin x)| ≤ 1/2 := by
    rw [abs_mul,abs_sign,one_mul]
    exact (e.signal_le x).trans e.lt.le
  linarith only [(abs_le.mp h).1]

def coin (x : ℝ) : Law Bool where
  mass b := (1 + sign b * (e.val * Real.sin x)) / 2
  positive b := lt_of_lt_of_le (by norm_num) (e.mass_le x b)
  total := by simp only [Fintype.sum_bool,sign,ite_true,Bool.false_eq_true,ite_false]; ring

theorem coin_mean (x : ℝ) : (e.coin x).mean sign = e.val * Real.sin x := by
  simp only [Law.mean,Fintype.sum_bool,coin,sign,ite_true,Bool.false_eq_true,ite_false]
  ring

theorem coin_flip (x : ℝ) (b : Bool) : (e.coin (-x)).mass (!b) = (e.coin x).mass b := by
  cases b <;> simp [coin,sign]

theorem coin_near (x : ℝ) :
    ∑ b, |(e.coin x).mass b - (e.coin 0).mass b| ≤ e.val := by
  have h (b : Bool) : |(e.coin x).mass b - (e.coin 0).mass b| ≤ e.val/2 := by
    rw [show (e.coin x).mass b - (e.coin 0).mass b = sign b * (e.val * Real.sin x)/2 by
      simp only [coin,Real.sin_zero]; ring,abs_div,abs_mul,abs_sign,one_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right (e.signal_le x) zero_le_two
  rw [Fintype.sum_bool]
  exact (add_le_add (h _) (h _)).trans_eq (add_halves _)

def law (t : ℝ) (u : Fin 2 → ℝ) : Law Bits :=
  Law.array fun j => e.coin (t * u j)

theorem lower (t : ℝ) (u : Fin 2 → ℝ) (w : Bits) : (1:ℝ)/16 ≤ (e.law t u).mass w := by
  simp only [law,Law.array,Fin.prod_univ_two]
  exact le_trans (by norm_num : (1:ℝ)/16 ≤ 1/4 * (1/4))
    (mul_le_mul (e.mass_le _ _) (e.mass_le _ _) (by norm_num) ((e.coin _).positive _).le)

theorem near (t : ℝ) (u : Fin 2 → ℝ) :
    ∑ w, |(e.law t u).mass w - (e.law 0 0).mass w| ≤ 2 * e.val := by
  simp only [law,zero_mul]
  refine (Change.array_le (fun j => e.coin (t * u j)) (fun _ => e.coin 0)).trans ?_
  rw [Fin.sum_univ_two,two_mul]
  exact add_le_add (e.coin_near _) (e.coin_near _)

theorem mean (t : ℝ) (u : Fin 2 → ℝ) (i : Fin 2) :
    (e.law t u).mean (fun w => sign (w i)) = e.val * Real.sin (t * u i) := by
  let f (j : Fin 2) (b : Bool) := if j = i then sign b else 1
  have h : (fun w : Bits => sign (w i)) = fun w => ∏ j, f j (w j) := by
    funext w
    simp [f]
  rw [h,law,Law.array_factor]
  rw [Fintype.prod_eq_single i]
  · simpa only [f,ite_true] using e.coin_mean (t * u i)
  exact fun j hj => by simp [f,hj]

theorem analytic (t : ℝ) (w : Bits) (u : Fin 2 → ℝ) :
    AnalyticAt ℝ (fun x => (e.law t x).mass w) u := by
  simp only [law,Law.array,coin]
  refine Finset.analyticAt_fun_prod _ fun j _ => ?_
  have hu : AnalyticAt ℝ (fun x : Fin 2 → ℝ => x j) u :=
    (ContinuousLinearMap.proj j : (Fin 2 → ℝ) →L[ℝ] ℝ).analyticAt u
  have hs : AnalyticAt ℝ (fun x => Real.sin (t * x j)) u :=
    Real.analyticAt_sin.comp ((analyticAt_const (v := t)).mul hu)
  exact (analyticAt_const.add (analyticAt_const.mul
    (analyticAt_const.mul hs))).div analyticAt_const (by norm_num)

theorem continuous (t : ℝ) (w : Bits) : Continuous fun x => (e.law t x).mass w :=
  continuous_iff_continuousAt.mpr fun u => (e.analytic t w u).continuousAt

end Gain
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag
end
