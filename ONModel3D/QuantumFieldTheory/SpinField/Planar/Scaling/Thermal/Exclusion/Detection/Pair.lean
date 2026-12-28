module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six.Union
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Many

/-! Read the six selected pairs as a schedule with no repeated job.
Only the implication from the matching event to the scheduled event is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection

namespace Six

open MeasureTheory
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Gap.Arm (BondState)
open Stress.Fixed.Gap.Arm.Band (Many Links active_reaches weight weight_nonneg fiber)
open Classical

variable {A : Finset Site} {s L : ℕ} {ω ρ : BondState A}
  {w : Pick} {μ : ProbabilityMeasure (SpinConfiguration 2)} {δ : ℝ}

private abbrev Job := Fin 2 × Fin 3

private def request (w : Pick) (j : Job) : Fin 2 × Site × Site :=
  (j.1, w (j.1, j.2, false), w (j.1, j.2, true))

private theorem located (hw : w ∈ choices s L ρ) (j : Job) :
    (request w j).2.1 ∈ cubeWall s ∧ (request w j).2.2 ∈ cubeWall L := by
  have h := Fintype.mem_piFinset.mp hw
  exact ⟨(active_reaches (h (j.1, j.2, false))).1, (active_reaches (h (j.1, j.2, true))).1⟩

private theorem scheduled (h : Matched w ω) (l : List Job) (hl : l.Nodup) :
    Links ω (l.map (request w)) := by
  induction l with
  | nil => exact True.intro
  | cons j l ih =>
    obtain ⟨i, j⟩ := j
    obtain ⟨hx, hl⟩ := List.nodup_cons.mp hl
    refine ⟨(h i).1 j, ?_, ih hl⟩
    intro a ha hi
    obtain ⟨⟨i', k⟩, hk, rfl⟩ := List.mem_map.mp ha
    change i' = i at hi
    subst i'
    exact (h i).2 j k fun he => hx (he ▸ hk)

/-- The toll is paid once per record and the crossing estimate six times. -/
theorem pairEstimate (h : Many μ A s L δ) : PairEstimate μ A s L δ := by
  intro ρ w hw
  let l := (Finset.univ : Finset Job).toList
  have hlen : (l.map (request w)).length = 6 := by
    rw [List.length_map, Finset.length_toList, Finset.card_univ]
    decide
  have h₁ := h ρ (l.map (request w)) (by
    intro a ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
    exact located hw j)
  rw [hlen] at h₁
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ω _ _ => weight_nonneg μ ω)) h₁
  intro ω hω
  obtain ⟨he, hm⟩ := Finset.mem_filter.mp hω
  exact Finset.mem_filter.mpr ⟨he, scheduled hm l (Finset.nodup_toList _)⟩

end Six

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection
end
