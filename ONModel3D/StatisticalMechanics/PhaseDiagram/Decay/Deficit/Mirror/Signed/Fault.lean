module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed.Pair

/-! Only the errors lose the signs of the shared parameter. The main term stays a single weighted sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed

open Finset

open MeasureTheory Cumulant

variable {ι Ω 𝒰 : Type} [MeasurableSpace Ω] {μ : Measure Ω}

variable [DecidableEq ι] {S : Batch ι Ω 𝒰 μ} {A : ℝ} {j e e' : ℕ} {s : State ι}
  {D : Dress ι Ω Unit} {C : Finset (Option ι)} {f g i : ι}

variable [Fintype 𝒰]

omit [DecidableEq ι] in
theorem Batch.error {z : ℝ} {F G : 𝒰 → ℝ}
    (he : ∀ u, |F u - G u| ≤ S.base.drift j * (S.base.unit ^ S.base.label * (A * z))) :
    |(∑ u, S.weight u * F u) - ∑ u, S.weight u * G u| ≤ S.base.error S.weight A j z := by
  rw [← sum_sub_distrib, Tower.error, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (he u) (abs_nonneg _)

omit [Fintype 𝒰] in
theorem Batch.tail (h : S.Good) (ha : 0 ≤ A) [Fintype ι] :
    12 * S.base.tail j * (S.base.unit ^ S.base.label * (A * S.base.weight s)) ≤
      S.base.drift j * (S.base.unit ^ S.base.label * (A * S.base.weight s)) := by
  have hg := h S.origin
  have hw : 0 < S.base.weight s := Tower.weight_pos hg s
  have hu : 1 ≤ S.base.unit := hg.unit_one
  exact mul_le_mul_of_nonneg_right (Tower.drift_ge hg j) (by positivity)

variable [Fintype ι] [IsProbabilityMeasure μ]

theorem Batch.Valid.near_last (V : S.Valid A j 2 2 s D) (h : S.Good) (ha : 0 ≤ A)
    (hp : S.Pair j s C f g) (hc : State.rest C f g = ∅) :
    |S.total s D - S.total (s.last j C) (S.base.lastDress j s D f g)| ≤
      S.base.error S.weight A j (S.base.weight s) := by
  refine Batch.error fun u => le_trans ?_ (Batch.tail h ha)
  have hv := (V u).near_last (h u) (hp.close u) hc (fun _ => 1)
  simp only [Fintype.sum_unique, abs_one, one_mul] at hv
  rw [term, term, hp.last_eq]
  exact hv

theorem Batch.Valid.near_more (V : S.Valid A j 2 2 s D) (h : S.Good) (ha : 0 ≤ A)
    (hp : S.Pair j s C f g) (hc : State.rest C f g ≠ ∅) :
    |S.total s D - (S.total (s.merge j C f) (S.base.mergeDress j s D f g) -
      ∑ U ∈ State.parts C f g,
        S.total (s.split j C f g U) (S.base.splitDress j s D f g))| ≤
      S.base.error S.weight A j (S.base.weight s) := by
  unfold total
  rw [sum_comm (s := State.parts C f g), ← sum_sub_distrib]
  simp only [← mul_sum, ← mul_sub]
  refine Batch.error fun u => le_trans ?_ (Batch.tail h ha)
  have hv := (V u).near_more (h u) (hp.close u) hc (fun _ => 1)
  simp only [Fintype.sum_unique, abs_one, one_mul] at hv
  simp only [term, hp.merge_eq, hp.split_eq]
  exact hv

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed
end
