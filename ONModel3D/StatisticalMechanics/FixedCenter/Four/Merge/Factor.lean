module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Merge.Bias
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Merge.Number

/-! For fixed total multiplicities the two factorial weights are the
weight of a single numbering multiplied by the number of numberings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Merge

open PhaseDiagram Finset
open XY.Current.Label
open Arrow (Pair Fiber merge net)

variable {V E : Type} [Fintype E] {n : E → ℕ}

def intensity (J : E → ℝ) (n : E → ℕ) :=
  XY.Current.weight (fun e => J e / 2) n

theorem intensity_nonneg {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (n : E → ℕ) :
    0 ≤ intensity J n :=
  XY.Current.weight_nonneg (fun e => div_nonneg (hJ e) zero_le_two) _

open scoped Classical in
theorem weight_decode (J : E → ℝ) (z : Fiber n) :
    XY.Current.weight (XY.Current.rate J) z.val.1 * XY.Current.weight (XY.Current.rate J) z.val.2 =
      intensity J n * Fintype.card {w : Sheet n // decode w = z} := by
  rw [card_decode, joint_weight]
  have hp : 0 < (Fintype.card (Numbering z) : ℝ) := by
    apply Nat.cast_pos.mpr
    unfold Numbering
    rw [Fintype.card_pi]
    exact prod_pos fun e _ => card_fibre_pos _
  have h := weight_prod J (joint z.val.1 z.val.2)
  have ht : (fun e => ∑ i, joint z.val.1 z.val.2 e i) = n :=
    funext fun e => (sum_joint z.val.1 z.val.2 e).trans (congrFun z.property e)
  rw [ht] at h
  exact (div_eq_iff hp.ne').mp h

open scoped Classical in
theorem sum_decode (J : E → ℝ) (n : E → ℕ) (f : Fiber n → ℝ) :
    (∑' z : Fiber n, XY.Current.weight (XY.Current.rate J) z.val.1 *
      XY.Current.weight (XY.Current.rate J) z.val.2 * f z) =
      intensity J n * ∑ w : Sheet n, f (decode w) := by
  let := Fintype.ofFinite (Fiber n)
  rw [tsum_fintype, ← Fintype.sum_fiberwise decode, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have h (w : {w : Sheet n // decode w = z}) : f (decode w.val) = f z := congrArg f w.property
  simp only [h, sum_const, card_univ, nsmul_eq_mul, weight_decode J z, mul_assoc]

open scoped Classical in
theorem sum_colored (u v : E → V) (J t : E → ℝ) (n : E → ℕ) (f : Pair E → ℝ) :
    (∑' z : Fiber n, Arrow.weight u v J t z.val * f z.val) =
      intensity J n * ∑ w : Sheet n, tilt u v t (net (decode w).val.1) *
        tilt u v 0 (net (decode w).val.2) * f (decode w).val := by
  let g (z : Fiber n) := tilt u v t (net z.val.1) * tilt u v 0 (net z.val.2) * f z.val
  refine Eq.trans ?_ (sum_decode J n g)
  refine tsum_congr fun z => ?_
  rw [Arrow.weight, atom_eq, atom_eq]
  unfold g
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Merge
end
