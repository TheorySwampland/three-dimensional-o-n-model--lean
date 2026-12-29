module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Count.Center

/-! A fixed layer hit controls the number of centers that can contain
all of the layer visits of a word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph ordinary tested)
open Equator.Arm.Opening.Guard
open Equator.Arm.Opening.Guard.Hole (crossing)
open Stress.Fixed.Construction.Displacement
open scoped ENNReal Classical

variable {Λ C : Finset Site} {z : ℤ} {t R : ℕ} {a b : ↥Λ}
local notation "G" => freeGraph betaChi_pos.le Λ

theorem sum_confined (ha : z < a.val 0) (hb : b.val 0 ≤ z) (hC : ∀ c ∈ C, c 0 = z)
    (P : Set (Finset ↥Λ)) :
    (∑ c ∈ C, sample 1 a b (confined z c R ∩ P)) ≤
      ((↑((2 * R + 1)^2 : ℕ)) : ℝ≥0∞) * sample 1 a b (tight z (2 * R) ∩ P) := by
  rw [sum_sample, sample, tested, ← ENNReal.tsum_mul_left]
  simp only [ite_mul, one_mul, zero_mul]
  refine tsum_le_tsum fun w => ?_
  by_cases hw : ordinary G 1 a b w = 0
  · simp only [hw, ite_self, mul_zero, le_refl]
  obtain ⟨i, hi, hiz⟩ := crossing hw ha hb
  let ok (c : Site) : Prop := w.toFinset ∈ confined z c R ∩ P
  let dec : DecidablePred ok := fun c => Classical.propDecidable (ok c)
  let S := @Finset.filter Site ok dec C
  have hmem (c : Site) : c ∈ S ↔ c ∈ C ∧ ok c := @Finset.mem_filter Site ok dec C c
  change (S.card : ℝ≥0∞) * ordinary G 1 a b w ≤ _
  by_cases hT : w.toFinset ∈ tight z (2 * R) ∩ P
  · rw [ite_eq_left hT]
    apply mul_le_mul_left _ _
    apply Nat.cast_le.mpr
    refine height_card (o := i.val) ?_ (fun c hc => hC c ((hmem c).mp hc).1)
    intro c hc
    have hok : w.toFinset ∈ confined z c R ∩ P := ((hmem c).mp hc).2
    have hconf := hok.1 i (List.mem_toFinset.mpr hi) hiz
    apply Hole.mem_cube.mpr
    rw [box_mem_iff] at hconf ⊢
    intro j
    have hj := hconf j
    simp only [Pi.sub_apply] at hj ⊢
    omega
  · have hempty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun c hc => by
      have hok : w.toFinset ∈ confined z c R ∩ P := ((hmem c).mp hc).2
      exact hT ⟨confined_tight hok.1, hok.2⟩
    rw [hempty, card_empty, Nat.cast_zero, zero_mul]
    exact zero_le

theorem sum_W (ha : z < a.val 0) (hb : b.val 0 ≤ z) (hC : ∀ c ∈ C, c 0 = z) :
    (∑ c ∈ C, sample 1 a b (confined z c R)) ≤
      ((↑((2 * R + 1)^2 : ℕ)) : ℝ≥0∞) * mass z (2 * R) a b := by
  simpa only [Set.inter_univ, ← mass_tight] using
    (sum_confined (R := R) ha hb hC (Set.univ : Set (Finset ↥Λ)))

theorem sum_B (ha : z < a.val 0) (hb : b.val 0 ≤ z) (hC : ∀ c ∈ C, c 0 = z) (ht : t ≤ 2 * R) :
    (∑ c ∈ C, sample 1 a b (confined z c R ∩ (tight z t)ᶜ)) ≤
      ((↑((2 * R + 1)^2 : ℕ)) : ℝ≥0∞) * (mass z (2 * R) a b - mass z t a b) := by
  have hr := sum_confined (R := R) ha hb hC ((tight z t : Set (Finset ↥Λ))ᶜ)
  change _ ≤ _ * sample 1 a b (tight z (2 * R) \ tight z t) at hr
  rwa [sample_sdiff a b (tight_mono ht), ← mass_tight, ← mass_tight] at hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
end
