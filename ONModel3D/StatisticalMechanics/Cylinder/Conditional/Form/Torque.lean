module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form.Cost
public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form.Size
public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Torque
import Mathlib.Tactic

/-! Pairing the rotation at j with a score at i gives a direct
link and a link summed against the absolute j-th row of the form.
Both the rows and columns of this second matrix are summable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form

open Finset MeasureTheory
open Sign (axis action)
open FixedCenter.Large.Sign (flip Blind)
open scoped InnerProductSpace

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {β h K : ℝ} {p : Site →+ T} {c : Fin N}
    {d : T → T → ℝ} {w : T → ℝ} {a : T → T → ℝ}
    {μ : Measure (T → Spin N)} [IsProbabilityMeasure μ]

def chain (d a : T → T → ℝ) (i j : T) := ∑ x, |d j x| * a i x

omit [AddCommGroup T] [DecidableEq T] in
theorem chain_row (hd : Regular d w) (ha : Rows a K) (i : T) : ∑ j, chain d a i j ≤ K := by
  unfold chain
  rw [sum_comm]
  refine (sum_le_sum fun x _ => ?_).trans (ha.row i)
  rw [← sum_mul]
  simp_rw [fun j => hd.symm j x]
  exact mul_le_of_le_one_left (ha.nonneg _ _) (hd.row x)

omit [AddCommGroup T] [DecidableEq T] in
theorem chain_col (hd : Regular d w) (ha : Rows a K) (i : T) : ∑ j, chain d a j i ≤ K := by
  unfold chain
  rw [sum_comm]
  refine (sum_le_sum fun x _ => ?_).trans (b := ∑ x, |d i x| * K) ?_
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (ha.col x) (abs_nonneg _)
  rw [← sum_mul]
  exact mul_le_of_le_one_left ((sum_nonneg fun _ _ => ha.nonneg i _).trans (ha.row i)) (hd.row i)

omit [AddCommGroup T] in
private theorem expansion (d : T → T → ℝ) (w : T → ℝ) (H : (T → Spin N) → ℝ)
    (c : Fin N) (j : T) (σ : T → Spin N) (Y : (T → ℤˣ) → ℝ) :
    cov H σ (drift d w c j σ) Y =
      -(σ j).val c * ((∑ x, 2 * d j x * cov H σ (fun ε => bit j ε * val x σ ε) Y) +
        w j * cov H σ (bit j) Y) := by
  have he : (fun ε => bit j ε * total d w j σ ε) =
      fun ε => (∑ x, 2 * d j x * (bit j ε * val x σ ε)) + w j * bit j ε := by
    funext ε
    simp only [total,mul_add,mul_sum,mul_left_comm (bit j ε),mul_comm (bit j ε) (w j)]
  unfold drift
  rw [cov_sub,cov_const,cov_mul,he,cov_add,cov_sum,cov_mul]
  simp only [cov_mul,zero_sub,neg_mul]

theorem bound_drift (hd : Regular d w) (ha : Budget μ (action β p h) K a) (hb : 0 ≤ β)
    (hh : |h| ≤ 1) (c : Fin N) (i j : T) :
    Bound μ (fun σ => cov (action β p h) σ (drift d w c j σ) (score β p h c i σ))
      (6 * scale β * wide p a i j + 4 * scale β * chain d (wide p a) i j) := by
  let H := action (N := N) β p h
  let R := wide p a
  let g x (σ : T → Spin N) := cov H σ (fun ε => bit j ε * val x σ ε) (score β p h c i σ)
  let b x := 2 * |d j x| * (2 * scale β * (R i j + R i x))
  have hs := scale_nonneg hb
  have hr := (ha.wide p).nonneg i j
  have hx (x : T) : Bound μ (fun σ => 2 * d j x * g x σ) (b x) := by
    have hv : Bound μ (g x) (2 * scale β * (R i j + R i x)) := by
      refine (ha.bound_cov hb (bit_val_reading N p j x) (score_reading hb hh p c i)
        zero_le_one hs).mono ?_
      rw [one_mul,show R i j = R j i from (ha.wide p).symm i j,
        show R i x = R x i from (ha.wide p).symm i x]
      exact mul_le_mul_of_nonneg_left (ha.rect_union _ _ _) (by positivity)
    exact hv.mul continuous_const (by positivity) (fun _ => by rw [abs_mul,abs_two])
  have hu := (ha.bound_cov hb (bit_reading N p j) (score_reading hb hh p c i)
    zero_le_one hs).mul (X := fun _ => w j) continuous_const zero_le_one (fun _ => hd.linear j)
  rw [one_mul,one_mul,ha.rect_comm (near p j) (near p i)] at hu
  have hy := Bound.sum (s := univ) (f := fun x σ => 2 * d j x * g x σ) (a := b) fun x _ => hx x
  simp_rw [expansion]
  refine ((hy.add hu).mul (by fun_prop : Continuous fun σ : T → Spin N => -(σ j).val c)
    zero_le_one (fun σ => by rw [abs_neg]; exact spin_le _ _)).mono ?_
  have he : ∑ x, b x =
      4 * scale β * ((∑ x, |d j x|) * R i j + chain d R i j) := by
    simp only [chain,sum_mul,← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun x _ => by unfold b; ring
  rw [one_mul,he]
  exact (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_of_le_one_left hr (hd.row j)) le_rfl) (by positivity : 0 ≤ 4 * scale β))
    le_rfl).trans_eq (by unfold R wide; ring)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form
end
