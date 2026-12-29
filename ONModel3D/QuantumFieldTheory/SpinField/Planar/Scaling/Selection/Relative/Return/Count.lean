module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Hole.Count

/-! For one height and displacement, a relative word contributes at
most once per missing site and all of its layer visits lie in the hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph ordinary)
open Equator.Arm.Opening.Guard
open Equator.Arm.Opening.Guard.Hole (Open crossing)
open Stress.Fixed.Construction.Displacement
open scoped ENNReal

variable {J X : Finset Site} {o x y : Site} {R m h : ℕ} {z : ℤ} {w : List ↥(box m)}

private theorem translated_missing (hx : x 0 = z) (hy : y 0 = -z)
    (hxy : x + y ∉ J ∧ x + y - o ∈ box R) : x + y ∈ missing J o R := by
  refine mem_filter.mpr ⟨?_, ?_, hxy.1⟩
  · simpa only [add_sub_cancel] using (mem_move (Λ := box R) o (x + y - o)).mpr hxy.2
  · rw [Pi.add_apply, hx, hy, add_neg_cancel]

theorem narrow_of_open (hx : x 0 = z) (hw : Open J o R x w)
    (hm : ∀ u ∈ missing J o R, ∀ v ∈ missing J o R, u - v ∈ box (2 * h)) :
    narrow (-z) (2 * h) w := by
  intro i hi j hj hiz hjz
  have hmi := translated_missing hx hiz (hw i hi)
  have hmj := translated_missing hx hjz (hw j hj)
  simpa only [add_sub_add_left_eq_sub] using hm _ hmi _ hmj

open scoped Classical in
theorem starts (hz : 0 < z) (hX : ∀ x ∈ X, x 0 = z) (b : ↥(box m)) (h0 : (0 : Site) ∈ box m)
    (hb : z + b.val 0 < 0) (hw : ordinary (freeGraph betaChi_pos.le (box m)) 1 ⟨0,h0⟩ b w ≠ 0) :
    (X.filter fun x => Open J o R x w).card ≤ (missing J o R).card := by
  obtain ⟨i, hi, hiz⟩ := crossing (h := -z) hw (by simpa using hz) (by omega)
  refine card_le_card_of_injOn (fun x => x + i.val) ?_ ?_
  · intro x hx
    obtain ⟨hmem, hopen⟩ := mem_filter.mp hx
    exact translated_missing (hX x hmem) hiz (hopen i hi)
  · intro x _ y _ he
    exact add_right_cancel he

theorem inner_sum (hz : 0 < z) (hX : ∀ x ∈ X, x 0 = z) (b : ↥(box m)) (h0 : (0 : Site) ∈ box m)
    (hb : z + b.val 0 < 0)
    (hm : ∀ u ∈ missing J o R, ∀ v ∈ missing J o R, u - v ∈ box (2 * h)) :
    (∑ x ∈ X, Hole.inner J o R x ⟨0,h0⟩ b) ≤
      (missing J o R).card * mass (-z) (2 * h) ⟨0,h0⟩ b := by
  classical
  unfold Hole.inner mass
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun w => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  by_cases hnarrow : narrow (-z) (2 * h) w
  · rw [ite_eq_left hnarrow]
    by_cases hw : ordinary (freeGraph betaChi_pos.le (box m)) 1 ⟨0,h0⟩ b w = 0
    · simp only [hw, mul_zero, le_refl]
    exact mul_le_mul_left (Nat.cast_le.mpr (starts hz hX b h0 hb hw)) _
  · have hempty : (X.filter fun x => Open J o R x w) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
        hnarrow (narrow_of_open (hX x (mem_filter.mp hx).1) (mem_filter.mp hx).2 hm)
    simp only [hempty, card_empty, Nat.cast_zero, zero_mul, zero_le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
end
