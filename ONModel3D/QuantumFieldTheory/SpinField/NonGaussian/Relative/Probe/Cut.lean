module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Deletion.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked.Split

/-! A word remaining in the clean box retains its first time moment after deleting exterior radii. For the other words the linear square bound pays a fraction of the second moment and the cost of the six faces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe

open Filter MeasureTheory Bridge Threshold
open Bridge.Prediction Bridge.Marked
open scoped ENNReal Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {Λ : Finset Site} {o : Site} {R r : ℕ} {a b : ↥Λ} {T Y : Finset ↥Λ}
  {m α : ℝ} {q : ↥Λ → ℝ}
local notation "G" => freeGraph betaChi_pos.le Λ

theorem mark_word (hq : 0 ≤ q) (hu : q ≤ 1)
    (hclean : ∀ i : ↥Λ, i.val-o ∈ box R → q i = 1) (hy : ∀ y ∈ Y, q y = 1)
    (ha : a.val-o ∈ box R) (hα : 0 ≤ α) (b : ↥Λ) (w : List ↥Λ) :
    ENNReal.ofReal (2*α) * read G 1 a b (fun r => ENNReal.ofReal (unitTime Y m r)) w ≤
      ENNReal.ofReal (2*α) * read G q a b (fun r => ENNReal.ofReal (unitTime Y m r)) w +
      ENNReal.ofReal (α^2) * read G 1 a b (fun r => ENNReal.ofReal (unitTime Y m r ^ 2)) w +
      ∑ e : Side, visits G (observedSites Λ (face o R e)) a b w := by
  by_cases h : ∀ j ∈ w, j.val-o ∈ box R
  · refine le_trans ?_ (le_self_add.trans le_self_add)
    refine mul_le_mul_right (read_mono G hq hu (fun i hi => hclean i (h i hi))
      (measurable_unitTime Y m).ennreal_ofReal ?_) _
    intro p _ _
    have he : stay Y (q*p) = stay Y p := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Pi.mul_apply,hy i hi,one_mul]
    rw [unitTime,unitTime,he]
  have hp := union_bound ha b w
  rw [kept,ite_eq_right h,zero_add] at hp
  have hs := square G 1 a b (measurable_unitTime Y m) hα
    (show (0:ℝ) ≤ 1/2 by norm_num) w
  rw [Trial.SquareBound,show 4 * α * (1/2) = 2*α by ring,
    show (4:ℝ) * (1/2)^2 = 1 by norm_num,ENNReal.ofReal_one,one_mul] at hs
  exact hs.trans (add_le_add le_add_self hp)

theorem mark_cut (hq : 0 ≤ q) (hu : q ≤ 1)
    (hclean : ∀ i : ↥Λ, i.val-o ∈ box R → q i = 1) (hy : ∀ y ∈ Y, q y = 1)
    (ha : a.val-o ∈ box R) (hα : 0 ≤ α) (hm : 0 < m)
    (hface : ∀ b ∈ T, ∀ e : Side,
      through G (observedSites Λ (face o R e)) a b ≤ ENNReal.ofReal (2*axial ν R))
    (hν : IsFreeBoundaryState betaChi ν) :
    ENNReal.ofReal (2*α) * ENNReal.ofReal (Trial.markMass G 1 a T Y / m) ≤
      ENNReal.ofReal (2*α) * ENNReal.ofReal (Trial.markMass G q a T Y / m) +
      ENNReal.ofReal (α^2) * (∑ b ∈ T, total G 1 a b (fun r => ENNReal.ofReal (unitTime Y m r ^ 2))) +
      ENNReal.ofReal (T.card * (12 * axial ν R)) := by
  rw [← row_first G zero_le_one le_rfl a T (fun _ _ => rfl : ∀ i ∈ Y, (1 : ↥Λ → ℝ) i = 1) hm,
    ← row_first G hq hu a T hy hm,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  have he : ENNReal.ofReal (T.card * (12 * axial ν R)) =
      ∑ _ ∈ T, ENNReal.ofReal (12 * axial ν R) := by
    rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  rw [he,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b hb => ?_
  have h := tsum_le_tsum (mark_word (m := m) hq hu hclean hy ha hα b)
  rw [tsum_add,tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,
    Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)] at h
  refine h.trans (add_le_add le_rfl ((Finset.sum_le_sum (fun e _ => hface b hb e)).trans ?_))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg zero_le_two (axial_nonneg hν R)),
    Finset.sum_const,Finset.card_univ,show Fintype.card Side = 6 by decide,nsmul_eq_mul]
  exact (congrArg ENNReal.ofReal (by push_cast; ring)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe
end
