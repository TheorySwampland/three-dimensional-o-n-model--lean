module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Sensor

/-! The missing common mass of the product of private letter laws
is at most the sum of the missing common masses on single tiles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Change

open UniqueCFT.Report (Law)

variable {A I : Type} [Fintype A]

private def overlap (p q : Law A) := ∑ a, min (p.mass a) (q.mass a)

private theorem overlap_nonneg (p q : Law A) : 0 ≤ overlap p q :=
  Finset.sum_nonneg fun a _ => le_min (p.positive a).le (q.positive a).le

private theorem overlap_le_one (p q : Law A) : overlap p q ≤ 1 :=
  (Finset.sum_le_sum (fun a _ => min_le_left (p.mass a) (q.mass a))).trans_eq p.total

private theorem distance (p q : Law A) :
    ∑ a, |p.mass a - q.mass a| = 2 * (1 - overlap p q) := by
  have h (a : A) : |p.mass a - q.mass a| =
      p.mass a + q.mass a - 2 * min (p.mass a) (q.mass a) := by
    rcases le_total (p.mass a) (q.mass a) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h]
      ring
    rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h]
    ring
  simp only [h,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    p.total,q.total,overlap]
  ring

private theorem missing (p q : I → Law A) (S : Finset I) :
    1 - ∏ i ∈ S, overlap (p i) (q i) ≤ ∑ i ∈ S, (1 - overlap (p i) (q i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have h := Finset.prod_le_one₀ (s := S) (fun j _ => overlap_nonneg (p j) (q j))
      (fun j _ => overlap_le_one (p j) (q j))
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    linarith only [ih,mul_nonneg (sub_nonneg.mpr (overlap_le_one (p i) (q i)))
      (sub_nonneg.mpr h)]

theorem array_le [Fintype I] [DecidableEq I] (p q : I → Law A) :
    ∑ y, |(Law.array p).mass y - (Law.array q).mass y| ≤
      ∑ i, ∑ a, |(p i).mass a - (q i).mass a| := by
  have h : (∏ i, overlap (p i) (q i)) ≤ overlap (Law.array p) (Law.array q) := by
    unfold overlap
    rw [Fintype.prod_sum (fun i a => min ((p i).mass a) ((q i).mass a))]
    refine Finset.sum_le_sum fun y _ => le_min ?_ ?_
    · exact Finset.prod_le_prod₀ (fun i _ => le_min ((p i).positive (y i)).le
        ((q i).positive (y i)).le) (fun _ _ => min_le_left _ _)
    exact Finset.prod_le_prod₀ (fun i _ => le_min ((p i).positive (y i)).le
      ((q i).positive (y i)).le) (fun _ _ => min_le_right _ _)
  simp_rw [distance,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((sub_le_sub_left h 1).trans (missing p q Finset.univ)) zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Change
end
