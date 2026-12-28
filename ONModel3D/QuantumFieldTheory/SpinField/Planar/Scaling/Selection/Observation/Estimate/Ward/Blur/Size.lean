module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur.Outer

/-! # A common volume bound for the unaveraged potentials -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

open Equator.Trace
open Equator.Trace.Source.Local (Supported samples Probe blur blur_delta blur_sub blur_sum blur_eq)
open Discrete.Cover (Law Layout Plateau box_le horizon wordRadius pairRadius Sizes FixedRadius)
open Speed (spacing error)
open Discrete (Raw)
open Tail (points nodes pairWeight scale)
open Contact (width width_bounds)

variable {ν : Law} {D : Finset Site} {p : RealTest} {i : Separate.Test}
    {n q m M r H : ℕ} {x : Fin n → Site} {a s : Spacing} {h ξ σ t : ℝ}

variable {y z : Site}

theorem potential_le (a : Spacing) (hh : H+2 ≤ M) (hz : z ∈ box M)
    (i j : Fin 3) (y : Site) :
    |potential a H z i j y| ≤ a.val * (M:ℝ)^2 := by
  have hx := (norm_le_pi_norm z i).trans (mem_box_norm.mp hz)
  rw [Int.norm_eq_abs] at hx
  have he := (Contact.flux_abs (by omega : 0 < H+2) j (y-z)).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hh) zero_le_two)
  have ha : 0 < a.val := a.property
  rw [potential,abs_mul,abs_div,abs_mul,abs_of_pos ha,abs_of_pos (by norm_num : 0 < (4:ℝ))]
  refine (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx ha.le) (by norm_num)) he (abs_nonneg _) (by positivity)).trans ?_
  linarith only [mul_nonneg ha.le (sq_nonneg (M:ℝ))]

theorem word_le (a : Spacing) (p : Layout m H M x) (k : Fin n) (i j : Fin 3) (y : Site) :
    |potential a H (x k) i j y| ≤ 3 * a.val * (M:ℝ)^2 := by
  have hh : H+2 ≤ M := by have := p.wide; have := p.outer; omega
  exact (potential_le a hh (box_le (Nat.div_le_self M 4) (p.center k)) i j y).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left a.property.le (by norm_num))
      (sq_nonneg _))

theorem joint_le {x : Fin 2 → Site} (p : Layout m (pairRadius a h x) M x)
    (ho : 8 * wordRadius a h ≤ M) (i j : Fin 3) (y : Site) :
    |jointPotential a h x i j y| ≤ 3 * a.val * (M:ℝ)^2 := by
  let R := wordRadius a h
  let J := pairRadius a h x
  have hm : J ≤ R := min_le_left ..
  have hw : 8 ≤ J := p.wide
  have hr : R+2 ≤ M := by change 8*R ≤ M at ho; omega
  have hj : J+2 ≤ M := by omega
  have hc (i) := box_le (Nat.div_le_self M 4) (p.center i)
  have hd (i) : x i - x 0 ∈ box M := by
    have hn : -x 0 ∈ box (M/4) := by simpa only [mem_box_norm,norm_neg] using p.center 0
    rw [sub_eq_add_neg]
    exact box_le (by omega : M/4+M/4 ≤ M) (Construction.Displacement.add_mem (p.center i) hn)
  rw [jointPotential,pairPotential]
  split
  · change |potential a R (x 0) i j y + ∑ k, potential a J (x k-x 0) i j (y-x 0)| ≤ _
    refine (abs_add_le _ _).trans ((add_le_add (potential_le a hr (hc 0) i j y)
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
        potential_le a hj (hd k) i j _))).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_two]
    ring
  change |∑ k, potential a J (x k) i j y| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ =>
    potential_le a hj (hc k) i j y).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_two]
  linarith only [mul_nonneg a.property.le (sq_nonneg (M:ℝ))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur
end
