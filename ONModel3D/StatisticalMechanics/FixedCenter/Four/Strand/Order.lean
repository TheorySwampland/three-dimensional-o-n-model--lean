module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand.Intensity

/-! The stronger of the two bonds has the smaller pressure derivative.
No largeness assumption on either strength enters this statement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand

open PhaseDiagram Finset
open Five.Angular (Flow atom Z)
open Arrow (total net law avg mean slope scale cov part joint)
open Merge (charge flux half Orientation)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J t : E → ℝ} {k c : E} {n : E → ℕ}

omit [DecidableEq V] in
theorem Link.pair_le (h : Link u v k c) (hoff : ∀ e, u e ≠ v e)
    (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (hs : J k ≤ J c) (hn : n k ≤ n c) :
    part u v J t n c + part u v J t (swap k c n) c ≤
      part u v J t n k + part u v J t (swap k c n) k := by
  obtain ⟨hk,hc⟩ := h.factor_swap hoff t n
  simp only [part_eq_factor, hc, hk, ← add_div]
  refine div_le_div_of_nonneg_right ?_
    (mul_pos (Arrow.Z_pos u v hJ _) (Arrow.Z_pos u v hJ _)).le
  linarith only [mul_nonneg (sub_nonneg.mpr (intensity_le h.ne hJ hs hn))
    (sub_nonneg.mpr (h.factor_le hoff t hn))]

omit [DecidableEq V] in
theorem Link.swap_le (h : Link u v k c) (hoff : ∀ e, u e ≠ v e)
    (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (hs : J k ≤ J c) (n : E → ℕ) :
    part u v J t n c + part u v J t (swap k c n) c ≤
      part u v J t n k + part u v J t (swap k c n) k := by
  rcases _root_.le_total (n k) (n c) with hn | hn
  · exact h.pair_le hoff hJ t hs hn
  have hh : swap k c n k ≤ swap k c n c := by rwa [swap_k, swap_c]
  have hi := h.pair_le hoff hJ t hs hh
  rw [swap_twice, add_comm, add_comm (part _ _ _ _ (swap _ _ _) k)] at hi
  exact hi

theorem Link.order (h : Link u v k c) (hoff : ∀ e, u e ≠ v e)
    (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (hs : J k ≤ J c) :
    slope u v J t c ≤ slope u v J t k := by
  have hh (e : E) := Arrow.hasSum_part u v hJ t e
  have he (e : E) : HasSum (fun n => part u v J t n e + part u v J t (swap k c n) e)
      (slope u v J t e + slope u v J t e) :=
    (hh e).add ((swapPerm k c).hasSum_iff.mpr (hh e))
  linarith only [hasSum_le (h.swap_le hoff hJ t hs) (he c) (he k)]

theorem Link.part_le (h : Link u v k c) (hoff : ∀ e, u e ≠ v e)
    (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (n : E → ℕ) :
    part u v J t n c ≤ joint u v J t n * n k := by
  rcases _root_.le_total (n c) (n k) with hn | hn
  · exact (Arrow.part_le u v hJ t n c).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (Arrow.joint_nonneg u v hJ t n))
  refine (le_trans ?_ (Arrow.part_le u v hJ t n k))
  rw [part_eq_factor, part_eq_factor]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.factor_le hoff t hn) (Merge.intensity_nonneg hJ n))
    (mul_pos (Arrow.Z_pos u v hJ _) (Arrow.Z_pos u v hJ _)).le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand
end
