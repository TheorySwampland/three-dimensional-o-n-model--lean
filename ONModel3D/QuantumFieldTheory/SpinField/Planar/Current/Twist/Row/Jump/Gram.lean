module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Label
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Linear
import Mathlib.Tactic.Abel
import Mathlib.Algebra.QuadraticDiscriminant

/-! The ordinary-leg Gram inequality in `twoleg/grid.md` (10).
The orientation sum keeps both external radii and works for a
depleted table. Repeated window labels are allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open NonGaussian.Bridge Switch StatisticalMechanics.PhaseDiagram XY
open Scaling.Thermal.Length.Arrival (four)

variable {I E α : Type} [Fintype I] [Fintype E] {G : Graph I E}

private theorem gram {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e)
    {F H : List (I × I) → ℝ} {a b c w : ℝ}
    (hw : 0 ≤ w)
    (ha : Mass G J (fun l => w * F l ^ 2) a)
    (hb : Mass G J (fun l => w * (F l * H l)) b)
    (hc : Mass G J (fun l => w * H l ^ 2) c) : b^2 ≤ a*c := by
  have hp (t : ℝ) : 0 ≤ a*(t*t) + (-2*b)*t + c := by
    have h := ((ha.const_mul (t*t)).sub (hb.const_mul (2*t))).add hc
    have h₀ := h.nonneg hJ (fun l => by
      convert mul_nonneg hw (sq_nonneg (t * F l - H l)) using 1
      ring)
    linarith only [h₀]
  have hd := discrim_le_zero hp
  unfold discrim at hd
  linarith only [hd]

variable [DecidableEq I] (G) (q : I → ℝ) (y v : I)

theorem four_formula (i j : I) :
    four G y v i j q = Real.sqrt (q y) * Real.sqrt (q v) * Real.sqrt (q i) * Real.sqrt (q j) *
      fourier G.charge (G.weaken q)
        (evaluation y * evaluation v / (evaluation i * evaluation j)) := by
  simp only [four, Sector.residual_eq, Sector.ratePower_add, Current.ratePower_single,
    Function.comp_apply, Current.monomial_mul, Current.monomial_single, pow_one,
    mul_comm (evaluation v) (evaluation y)]
  ring

private def first (y v : I) (l : List (I × I)) := orient l (evaluation y / evaluation v)

private def mark (q : I → ℝ) (y v i : I) (l : List (I × I)) :=
  Real.sqrt (q i) ^ 2 * orient l (evaluation y * evaluation v / (evaluation i)^2)

local macro "collect" : tactic =>
  `(tactic| (apply Additive.ofMul.injective
             simp only [ofMul_mul,ofMul_div,ofMul_pow,ofMul_one,ofMul_inv]
             abel))

omit [DecidableEq I] in
private theorem first_mark (i : I) :
    Mass G (G.weaken q)
      (fun l => (Real.sqrt (q y) * Real.sqrt (q v)) * (first y v l * mark q y v i l))
      (response G q y i * response G q i v) := by
  let p := evaluation y / evaluation i
  let r := evaluation v / evaluation i
  have h := (Mass.fourier_product G (G.weaken_nonneg q) p r).const_mul
    (Real.sqrt (q y) * Real.sqrt (q v) * Real.sqrt (q i)^2)
  rw [response_comm G q i v, response, response]
  have he : p*r = evaluation y * evaluation v / (evaluation i)^2 := by
    unfold p r
    collect
  have hd : p/r = evaluation y / evaluation v := div_div_div_cancel_right ..
  rw [he,hd] at h
  unfold p r at h
  convert h using 1
  · funext l
    unfold first mark
    ring
  · ring

private theorem mark_mark (i j : I) :
    Mass G (G.weaken q)
      (fun l => (Real.sqrt (q y) * Real.sqrt (q v)) * (mark q y v i l * mark q y v j l))
      (response G q i j * four G y v i j q) := by
  let p := evaluation y * evaluation v / (evaluation i * evaluation j)
  let r := evaluation i / evaluation j
  have he : p*r = evaluation y * evaluation v / (evaluation j)^2 := by unfold p r; collect
  have hd : p/r = evaluation y * evaluation v / (evaluation i)^2 := by unfold p r; collect
  have h := (Mass.fourier_product G (G.weaken_nonneg q) p r).const_mul
    (Real.sqrt (q y) * Real.sqrt (q v) * Real.sqrt (q i)^2 * Real.sqrt (q j)^2)
  rw [he,hd] at h
  unfold p r at h
  rw [response,four_formula]
  convert h using 1
  · funext l
    unfold mark
    ring
  · ring

theorem gram_weighted (T : Finset α) (P : α → I) (d : α → ℝ) :
    (∑ i ∈ T, d i * (response G q y (P i) * response G q (P i) v))^2 ≤
      response G q y v * ∑ i ∈ T, ∑ j ∈ T,
        d i * d j * (response G q (P i) (P j) * four G y v (P i) (P j) q) := by
  let w := Real.sqrt (q y) * Real.sqrt (q v)
  refine gram (G := G) (F := first y v) (H := fun l => ∑ i ∈ T, d i * mark q y v (P i) l)
    (G.weaken_nonneg q) (show 0 ≤ w by unfold w; positivity) ?_ ?_ ?_
  · exact (Mass.fourier_single G (G.weaken_nonneg q) (evaluation y / evaluation v)).const_mul w
  · refine (Mass.sum T fun i _ => (first_mark G q y v (P i)).const_mul (d i)).congr fun l => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    unfold w
    exact Finset.sum_congr rfl fun _ _ => by ring
  · refine (Mass.sum T fun i _ => Mass.sum T fun j _ =>
      (mark_mark G q y v (P i) (P j)).const_mul (d i * d j)).congr fun l => ?_
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    unfold w
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem gram_window (T : Finset α) (P : α → I) :
    (∑ i ∈ T, response G q y (P i) * response G q (P i) v)^2 ≤
      response G q y v * ∑ i ∈ T, ∑ j ∈ T,
        response G q (P i) (P j) * four G y v (P i) (P j) q := by
  simpa only [one_mul] using gram_weighted G q y v T P (fun _ => 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
end
