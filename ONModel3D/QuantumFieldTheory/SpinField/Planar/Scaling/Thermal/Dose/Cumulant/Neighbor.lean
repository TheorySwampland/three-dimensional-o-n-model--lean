module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest.Radius

/-! The K-th neighbor radius, including all coincidences of positions.
It is used in two ways. Closed balls of radius below the cutoff contain
at least K other labels. Strict balls contain fewer than K others. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant

open Finset Forest
open StatisticalMechanics.PhaseDiagram (LatticeBond)

variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} {R : ℝ}
  {x : I → LatticeBond} {r : I → ℝ}

def Near (R : ℝ) (K : ℕ) (x : I → LatticeBond) (r : I → ℝ) : Prop :=
  Radius R K x r ∧ ∀ i, r i ≤ R ∧ ∀ S : Finset I, i ∈ S →
    (∀ j ∈ S, i ≠ j → gap (x i) (x j) < r i) → S.card ≤ K

private theorem near_point (hR : 0 < R) (hK : 0 < K) (x : I → LatticeBond) (i : I) :
    ∃ t : ℝ, (0 < t ∧ (t < R →
      K ≤ (univ.filter fun j => i ≠ j ∧ gap (x i) (x j) ≤ t).card)) ∧
      t ≤ R ∧ ∀ S : Finset I, i ∈ S →
        (∀ j ∈ S, i ≠ j → gap (x i) (x j) < t) → S.card ≤ K := by
  let d := fun j => gap (x i) (x j)
  let Q := fun t => K ≤ (univ.filter fun j => i ≠ j ∧ d j ≤ t).card
  let D := insert R ((univ.image d).filter Q)
  obtain ⟨t,ht,hmin⟩ := exists_min_image D id (insert_nonempty ..)
  refine ⟨t, ?_, hmin R (mem_insert_self ..), ?_⟩
  · rcases mem_insert.mp ht with rfl | h
    · exact ⟨hR,fun h => (lt_irrefl _ h).elim⟩
    · obtain ⟨h,hq⟩ := mem_filter.mp h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact ⟨gap_pos ..,fun _ => hq⟩
  · intro S hi hs
    by_contra! h
    have hc : K ≤ (S.erase i).card := by rw [card_erase_of_mem hi]; omega
    obtain ⟨j,hj,hmax⟩ := exists_max_image (S.erase i) d
      (card_pos.mp (hK.trans_le hc))
    have hq : Q (d j) := by
      refine hc.trans (card_le_card fun k hk => mem_filter.mpr ⟨mem_univ _, ?_,hmax k hk⟩)
      exact (ne_of_mem_erase hk).symm
    exact (hs j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm).not_ge
      (hmin (d j) (mem_insert_of_mem (mem_filter.mpr ⟨mem_image_of_mem d (mem_univ j),hq⟩)))

theorem near_exists (hR : 0 < R) (hK : 0 < K) (x : I → LatticeBond) :
    ∃ r : I → ℝ, Near R K x r := by
  choose r hr hr' using near_point hR hK x
  exact ⟨r,hr,hr'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant
end
