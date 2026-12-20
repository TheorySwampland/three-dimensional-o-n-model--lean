module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Test
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Angle

/-! Retain the angles on T and fill the discarded sites with the unit
angle, as in os/vector/patch.md, lines 39–43. Each discarded coordinate
costs at most the diameter of the circle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open MeasureTheory
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Amplitude (read put continuous_read continuous_put)
open scoped unitInterval

variable {A B D T : Finset Site} {F : C(↥B → Circle,ℝ)}

def trim (hB : T ⊆ B) (hA : T ⊆ A) (F : C(↥B → Circle,ℝ)) : C(↥A → Circle,ℝ) :=
  F.comp ⟨fun z => put hB 1 (read hA z), (continuous_put hB 1).comp (continuous_read hA)⟩

theorem trim_apply (hB : T ⊆ B) (hA : T ⊆ A) (F : C(↥B → Circle,ℝ)) (z : ↥A → Circle) :
    trim hB hA F z = F (put hB 1 (read hA z)) := rfl

theorem continuous_trim (hB : T ⊆ B) (hA : T ⊆ A) : Continuous (trim hB hA) :=
  ContinuousMap.continuous_precomp
    ⟨fun z => put hB 1 (read hA z), (continuous_put hB 1).comp (continuous_read hA)⟩

theorem UnitTest.trim (hF : UnitTest B F) (hB : T ⊆ B) (hA : T ⊆ A) :
    UnitTest T (trim hB hA F) := by
  let G : C(↥T → Circle,ℝ) := F.comp ⟨put hB 1, continuous_put hB 1⟩
  have hg : UnitTest T G := by
    intro i z w he
    have h := hF ⟨i.val,hB i.property⟩ (put hB 1 z) (put hB 1 w) (by
      intro j hj
      by_cases ht : j.val ∈ T
      · simp only [put, dite_eq_left ht]
        exact he ⟨j.val,ht⟩ (fun hji => hj (Subtype.ext (congrArg (fun u : ↥T => u.val) hji)))
      · simp [put, ht])
    rw [ite_eq_left (hB i.property)] at h
    rw [ite_eq_left i.property]
    refine h.trans_eq ?_
    simp only [put, dite_eq_left i.property]
  exact hg.pull hA

theorem abs_alignedMean_sub_le (β : ℝ) (D : Finset Site) (ρ : Site → ℝ)
    {G H : C(↥D → Circle,ℝ)} {C : ℝ} (h : ∀ z, |G z - H z| ≤ C) :
    |alignedMean β D ρ G - alignedMean β D ρ H| ≤ C := by
  have hi (U : C(↥D → Circle,ℝ)) :
      Integrable (fun t => angular β D ρ ρ 0 t U) (squareLaw β D ρ).toMeasure :=
    (continuous_angular β D ρ ρ 0 U).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [alignedMean, alignedMean, ← integral_sub (hi G) (hi H), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := C) ?_).trans_eq (by simp)
  refine ae_of_all _ fun t => ?_
  have he : angular β D ρ ρ 0 t (G-H) = angular β D ρ ρ 0 t G - angular β D ρ ρ 0 t H := by
    simp only [angular, mean, ContinuousMap.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [Real.norm_eq_abs, ← he, abs_le]
  have hlo : ContinuousMap.const _ (-C) ≤ G-H := fun z => (abs_le.mp (h z)).1
  have hhi : G-H ≤ ContinuousMap.const _ C := fun z => (abs_le.mp (h z)).2
  have hm := angular_mono β D ρ ρ 0 t
  exact ⟨(angular_const β D ρ ρ 0 t (-C)).symm.trans_le (hm hlo),
    (hm hhi).trans_eq (angular_const β D ρ ρ 0 t C)⟩

theorem abs_alignedMean_trim (hF : UnitTest B F) (hB : T ⊆ B) (hA : T ⊆ A)
    (gB : B ⊆ D) (gA : A ⊆ D) (β : ℝ) (ρ : Site → ℝ) :
    |alignedMean β D ρ (pull gB F) - alignedMean β D ρ (pull gA (trim hB hA F))| ≤
      2 * ((B \ T).card : ℝ) := by
  refine abs_alignedMean_sub_le β D ρ fun z => ?_
  refine hF.change (read gB z) (put hB 1 (read hA (read gA z))) (B \ T) ?_
  intro i hi
  have ht : i.val ∈ T := by
    by_contra hn
    exact hi (Finset.mem_sdiff.mpr ⟨i.property,hn⟩)
  rw [put, dite_eq_left ht]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
end
