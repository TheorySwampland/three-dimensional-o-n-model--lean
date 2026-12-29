module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Count.Center.Lower

/-! Pay for the omitted centers by the six exterior faces of the
inner box. This leaves the center count on the same finite free graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open Filter Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos axial axial_nonneg)
open NonGaussian.Bridge (freeGraph tested)
open NonGaussian.Bridge.Prediction (Side face kept observedSites through union_bound eventually_face)
open Equator.Arm.Opening.Guard
open scoped ENNReal Classical

variable {Λ : Finset Site} {z : ℤ} {l t R N r : ℕ} {a b : ↥Λ} {x y : Site}
    {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)}
local notation "G" => freeGraph betaChi_pos.le Λ

theorem mass_inside (ha : a.val ∈ box N) :
    mass z t a b ≤ sample 1 a b (tight z t ∩ inBox N) +
      ∑ e : Side, through G (observedSites Λ (face 0 N e)) a b := by
  rw [mass_tight]
  simp only [sample, tested, ite_mul, one_mul, zero_mul, through]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), ← tsum_add]
  refine tsum_le_tsum fun w => ?_
  by_cases ht : w.toFinset ∈ tight z t
  · rw [ite_eq_left ht]
    have hk : w.toFinset ∈ tight z t ∩ inBox N ↔ ∀ i ∈ w, i.val - (0 : Site) ∈ box N := by
      simp only [Set.mem_inter_iff, ht, true_and, inBox, Set.mem_ofPred_eq, List.mem_toFinset, sub_zero]
    simpa only [kept, ← hk] using union_bound (o := 0) (R := N) (a := a)
      (by simpa only [sub_zero] using ha) b w
  · rw [ite_eq_right ht]
    exact zero_le

theorem mass_centers (ha : z < a.val 0) (hb : b.val 0 ≤ z) (hN : a.val ∈ box N) (hR : t + l ≤ R) :
    ((↑((2 * l + 1)^2 : ℕ)) : ℝ≥0∞) * mass z t a b ≤
      (∑ c ∈ slice (N + l) z, sample 1 a b (touch c l ∩ confined z c R)) +
        ((↑((2 * l + 1)^2 : ℕ)) : ℝ≥0∞) * ∑ e : Side, through G (observedSites Λ (face 0 N e)) a b := by
  refine (mul_le_mul_right (mass_inside (z := z) (t := t) (b := b) hN) _).trans ?_
  rw [mul_add]
  exact add_le_add (sum_touch_confined ha hb hR) le_rfl

theorem eventually_mass_centers (hν : IsFreeBoundaryState betaChi ν)
    (hx : x ∈ box r) (hy : y ∈ box r) (hr : 2 * r ≤ N) (hR : t + l ≤ R)
    (hz : z < x 0) (hz' : y 0 ≤ z) :
    ∀ᶠ Λ : Finset Site in atTop, ∀ a b : ↥Λ, a.val = x → b.val = y →
      ((↑((2 * l + 1)^2 : ℕ)) : ℝ≥0∞) * mass z t a b ≤
        (∑ c ∈ slice (N + l) z, sample 1 a b (touch c l ∩ confined z c R)) +
          ((↑((2 * l + 1)^2 : ℕ)) : ℝ≥0∞) * ENNReal.ofReal (12 * axial ν N) := by
  have hface := eventually_all.mpr (fun e => eventually_face (o := 0) hν
    (by simpa only [sub_zero] using hx) (by simpa only [sub_zero] using hy) hr e)
  filter_upwards [hface] with Λ hΛ a b hax hby
  have ha : a.val ∈ box N := hax.symm ▸ Hole.box_grow (by omega : r ≤ N) hx
  refine (mass_centers (a := a) (b := b) (hax.symm ▸ hz) (hby.symm ▸ hz') ha hR).trans
    (add_le_add le_rfl (mul_le_mul_right ?_ _))
  refine (sum_le_sum fun e _ => hΛ e a b hax hby).trans_eq ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg zero_le_two (axial_nonneg hν N)),
    sum_const, card_univ, show Fintype.card Side = 6 by decide, nsmul_eq_mul]
  congr 1
  norm_num
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
end
