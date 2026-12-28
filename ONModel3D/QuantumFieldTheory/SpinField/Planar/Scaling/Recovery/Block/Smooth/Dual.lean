module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Smooth.Weight

/-! # The cost of moving and rounding signed weights

An arbitrary bounded lattice reading with a common modulus of continuity
can be paired against the redistributed weights on the enlarged board. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Smooth.Cover

open Critical QFTInfra.Foundation
open Recovery.Smooth (board)
open scoped Classical

variable {U W : Set (Point 2)} {K : ℕ} {ι : Type} [Fintype ι] {r C ε M D : ℝ} {a : Spacing}
    {V : Finset Site} {w : Site → ℝ} {b : ι → ℝ} (T : Cover U W K ι r)

def difference (a : Spacing) (V : Finset Site) (w : Site → ℝ) (b : ι → ℝ) (x : Site) : ℝ :=
  (if x ∈ V then w x else 0) - T.expand a b x

theorem difference_bound (ha : a.val ≤ r/4) (hC : 0 < C)
    (hV : (↑V : Set Site) ⊆ location a ⁻¹' U) (hw : ∀ x ∈ V, |w x| ≤ C)
    (hb : ∀ y, |T.expand a (T.coefficient a V w) y - T.expand a b y| ≤ 1)
    (x : Site) : |T.difference a V w b x| ≤ 1000001*C+1 := by
  have hv : |if x ∈ V then w x else 0| ≤ C := by
    split
    · exact hw x ‹_›
    · rw [abs_zero]
      exact hC.le
  unfold difference
  have hu := abs_sub_abs_le_abs_sub (T.expand a b x) (T.expand a (T.coefficient a V w) x)
  rw [abs_sub_comm] at hu
  refine (abs_sub _ _).trans ?_
  linarith only [hv,hu,hb x,T.expand_bound ha hC hV hw x]

theorem pair_difference (hV : (↑V : Set Site) ⊆ location a ⁻¹' U)
    (b : ι → ℝ) (w F : Site → ℝ) :
    ∑ x ∈ board (fine K a), T.difference a V w b x * F x =
      (∑ x ∈ V, w x * F x) - ∑ x ∈ board (fine K a), T.expand a b x * F x := by
  simp only [difference,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul]
  rw [← Finset.sum_filter]
  have he : (board (fine K a)).filter (· ∈ V) = V := by
    ext x
    exact Finset.mem_filter.trans ⟨And.right,fun hx => ⟨T.included (hV hx),hx⟩⟩
  rw [he]

theorem redistribute (ha : a.val ≤ r/4) (hC : 0 < C) (hD : 0 ≤ D)
    (hV : (↑V : Set Site) ⊆ location a ⁻¹' U) (hw : ∀ x ∈ V, |w x| ≤ C)
    (F : Site → ℝ) (hF : ∀ x y, dist (location a x) (location a y) ≤ 4*r →
      |F x - F y| ≤ D) :
    |(∑ x ∈ V, w x * F x) -
      ∑ y ∈ board (fine K a), T.expand a (T.coefficient a V w) y * F y| ≤
      (board (fine K a)).card * (C * D) := by
  simp only [expand_coefficient, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  have hs : V ⊆ board (fine K a) := fun _ hx => T.included (hV hx)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hs))
    (mul_nonneg hC.le hD))
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun x hx => ?_
  have he : w x * F x - (∑ y ∈ board (fine K a), w x * T.transfer a x y * F y) =
      w x * ∑ y ∈ board (fine K a), T.transfer a x y * (F x - F y) := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,T.transfer_total ha,
      one_mul,Finset.mul_sum,mul_assoc]
  rw [he,abs_mul]
  refine mul_le_mul (hw _ hx) ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _) hC.le
  refine le_trans (Finset.sum_le_sum (g := fun y => T.transfer a x y * D) ?_) ?_
  · intro y _
    rw [abs_mul, abs_of_nonneg (T.transfer_nonneg ha _ _)]
    by_cases h : T.transfer a x y = 0
    · rw [h,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (hF x y (T.transfer_close (hV hx) h))
      (T.transfer_nonneg ha x y)
  rw [← Finset.sum_mul,T.transfer_total ha,one_mul]

theorem dual_bound (ha : a.val ≤ r/4) (hC : 0 < C) (hD : 0 ≤ D)
    (hV : (↑V : Set Site) ⊆ location a ⁻¹' U) (hw : ∀ x ∈ V, |w x| ≤ C)
    (hε : 0 < ε) (hb : ∀ y, |T.expand a (T.coefficient a V w) y - T.expand a b y| ≤ ε)
    (F : Site → ℝ) (hM : ∀ x ∈ board (fine K a), |F x| ≤ M)
    (hF : ∀ x y, dist (location a x) (location a y) ≤ 4*r → |F x - F y| ≤ D) :
    |∑ x ∈ board (fine K a), T.difference a V w b x * F x| ≤
      (board (fine K a)).card * (C * D + ε * M) := by
  rw [pair_difference T hV,mul_add]
  refine (abs_sub_le _ (∑ x ∈ board (fine K a), T.expand a (T.coefficient a V w) x * F x) _).trans
    (add_le_add (T.redistribute ha hC hD hV hw F hF) ?_)
  rw [← Finset.sum_sub_distrib, ← nsmul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ ?_)
  intro x hx
  rw [← sub_mul,abs_mul]
  exact mul_le_mul (hb x) (hM x hx) (abs_nonneg _) hε.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Smooth.Cover
end
