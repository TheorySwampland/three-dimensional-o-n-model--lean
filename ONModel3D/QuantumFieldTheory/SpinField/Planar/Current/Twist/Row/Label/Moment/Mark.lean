module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked.Odd

/-! Applying the transverse insertion operator with a remaining
charged sector. This deals equally with a single bridge and with one
chosen path of a two-chain pairing. The second path need not be
disclosed before marking the first. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

open MeasureTheory NonGaussian.Bridge Chain Sector
open Occupation (unit marked marked_nonneg marked_cons active marked_equation)
open scoped ENNReal

variable {I E : Type} {q r : I → ℝ}

def marks (q : I → ℝ) (L : List I) (r : I → ℝ) : ℝ :=
  (L.map fun i => q i - r i).prod

theorem marks_nonneg (hr : r ≤ q) (L : List I) : 0 ≤ marks q L r := by
  induction L with
  | nil => exact zero_le_one
  | cons i _ ih => exact mul_nonneg (sub_nonneg.mpr (hr i)) ih

theorem continuous_marks (q : I → ℝ) (L : List I) : Continuous (marks q L) := by
  induction L with
  | nil => exact continuous_const
  | cons i _ ih => exact (continuous_const.sub (continuous_apply i)).mul ih

variable [Fintype I] [Fintype E] [DecidableEq I] (G : Graph I E)
    (y a : I) (L : List I) (p n : I → ℕ)

theorem marked_lower (hr : 0 ≤ r) (ht : r ≤ q) (hu : q ≤ 1) :
    marks q L r * tagged G r p n ≤ marked G L p n r := by
  induction L with
  | nil => rw [marks, List.map_nil, List.prod_nil, one_mul]; exact le_rfl
  | cons i L ih =>
    have hh := ht.trans hu
    rw [marks, List.map_cons, List.prod_cons, mul_assoc, marked_cons G hr]
    refine (mul_le_mul (sub_le_sub (hu i) le_rfl) ih
      (mul_nonneg (marks_nonneg ht L) (tagged_nonneg ..)) (sub_nonneg.mpr (hh i))).trans ?_
    exact le_add_of_nonneg_right (div_nonneg (add_nonneg (marked_nonneg G hr hh _ _ _)
      (marked_nonneg G hr hh _ _ _)) zero_le_two)

theorem closed_nonneg (hr : 0 ≤ r) (hu : r ≤ 1) :
    0 ≤ Occupation.close a (marked G L) p n r := by
  simp only [Occupation.close, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (marked_nonneg G hr hu _ _ _))
    (mul_nonneg (Nat.cast_nonneg _) (marked_nonneg G hr hu _ _ _))

theorem close_at (hr : 0 ≤ r) (hu : r ≤ 1) :
    marked G L p n r ≤ Occupation.close a (marked G L) (p + unit a) n r := by
  simp only [Occupation.close, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (Nat.cast_nonneg _) (marked_nonneg G hr hu _ _ _))
  rw [show p + unit a - unit a = p from funext fun _ => Nat.add_sub_cancel _ _]
  exact le_mul_of_one_le_left (marked_nonneg G hr hu _ _ _)
    (by simp only [unit, Pi.add_apply, Pi.single_eq_same, Nat.cast_add, Nat.cast_one]
        exact le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem marked_identity (hq : 0 ≤ q) (hu : q ≤ 1) :
    (∑ b, ∫⁻ h, ENNReal.ofReal (Occupation.close b (marked G L) p n (h 0))
        ∂Walk.paths G y b (initial q)) = ENNReal.ofReal (active y (marked G L) p n q) := by
  let T (b : I) := ⇑(Occupation.close b (marked G L) p n)
  have hT (b : I) : Continuous (T b) := (Occupation.close b (marked G L) p n).continuous
  rw [endpoint_sum G T hT]
  refine Walk.integral_eq G (Q := 1) (F := fun b r => active b (marked G L) p n r) hT
    (fun _ => (active _ (marked G L) p n).continuous)
    (fun _ _ hr ht => closed_nonneg G _ L p n hr ht) ?_ ?_ y (initial q) hq hu
  · intro i r hr ht
    exact add_nonneg (marked_nonneg G hr ht _ _ _) (marked_nonneg G hr ht _ _ _)
  exact fun i r hr _ => marked_equation G L i p n r hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
