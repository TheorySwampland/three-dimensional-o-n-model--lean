module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Switch

/-! During restoration, cutting the next cube changes each term by a
single local magnetic leg. The leg stays outside any previous cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

namespace ContactGrid

variable {n r r' t : ℕ} {b : Spacing} {x : Site}
    {Z : Finset Site} {q : Site → ℝ} {Y : Fin n → Finset Site} {g : Fin n → Site → ℝ}
    {l : Fin n → Fin 2} {R d M P U C L : ℝ} {X H : Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}

theorem cutWeight_cutWeight (hr : r ≤ r') (x : Site) (g : Fin n → Site → ℝ) :
    cutWeight r' x (cutWeight r x g) = cutWeight r' x g := by
  funext i y
  by_cases hy : y - x ∈ box (8*r')
  · simp [cutWeight, hy]
  have hn : y - x ∉ box (8*r) := by
    intro hh
    apply hy
    exact mem_box_norm.mpr ((mem_box_norm.mp hh).trans
      (Nat.cast_le.mpr (Nat.mul_le_mul_left _ hr)))
  simp [cutWeight, hy, hn]

theorem change_cut_le (r : ℕ) (x : Site) (g : Fin n → Site → ℝ) (i k : Fin n) (y : Site) :
    |changeWeight g (cutWeight r x g) i k y| ≤ |g k y| := by
  by_cases hk : k = i
  · subst k
    rw [changeWeight_self, Pi.sub_apply, cutWeight]
    split
    · rw [sub_zero]
    · rw [sub_self, abs_zero]
      exact abs_nonneg _
  · rcases changeWeight_other g (cutWeight r x g) hk with he | he
    · rw [he]
    · rw [he]
      exact cutWeight_bound

theorem Beyond.change_cut (hy : Beyond r x Y g) (r' : ℕ) (i : Fin n) :
    Beyond r x Y (changeWeight g (cutWeight r' x g) i) := by
  intro k y hm hn
  apply hy k y hm
  exact abs_pos.mp ((abs_pos.mpr hn).trans_le (change_cut_le _ _ _ _ _ _))

theorem change_cut_local (r : ℕ) (hR : 8 ≤ R) (x : Site) (Y : Finset Site)
    (g : Fin n → Site → ℝ) (i : Fin n) :
    Localizes b (R * (b.val * r)) x Y (changeWeight g (cutWeight r x g) i i) := by
  intro y _ hn
  by_cases hh : y - x ∈ box (8 * r)
  · exact (site_of_cut hh).trans (mul_le_mul_of_nonneg_right hR
      (mul_nonneg b.property.le (Nat.cast_nonneg _)))
  · exact (hn (by rw [changeWeight_self, Pi.sub_apply, cutWeight, ite_eq_right hh, sub_self])).elim

theorem Region.change_cut (hy : Region b R x Y) (hR : 8 ≤ R)
    (hM : 0 ≤ M) (hg : ∀ i y, y ∈ Y i → |g i y| ≤ M)
    (hr : 0 < r) (hr' : b.val * r ≤ 1) (i : Fin n) :
    Envelope b R x Y (changeWeight g (cutWeight r x g) i)
      (legScale i (b.val * r)) (fun _ => M) :=
  hy.leg i (le_mul_of_one_le_right b.property.le (by exact_mod_cast hr)) hr' hM
    (fun k y hm => (change_cut_le _ _ _ _ _ _).trans (hg k y hm))
    (change_cut_local r hR x _ g i)

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
