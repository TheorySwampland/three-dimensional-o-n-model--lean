module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Plate

/-! Cubes selected for prediction are mutually distant. Each active
cube also stays away from every microscopic spectator, even if two
spectators coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction

open Cumulant Forest Finset
open StatisticalMechanics.PhaseDiagram (LatticeBond)

variable {I : Type} [Fintype I] [DecidableEq I] {x : I → LatticeBond} {r : I → ℝ}
  {B η : ℝ} {s : Finset I} {g : I → I} {k K : ℕ}

/-- Work only with nonempty remaining groups. -/
abbrev Cell (g : I → I) (s : Finset I) := ↥(leftover g s)

def pivot (A : Cell g s) : I :=
  Classical.choose (ne_empty_iff_nonempty.mp (mem_leftover.mp A.property).1)

theorem pivot_mem (A : Cell g s) : pivot A ∈ A.val :=
  Classical.choose_spec (ne_empty_iff_nonempty.mp (mem_leftover.mp A.property).1)

theorem different {A A' : Cell g s} (hne : A ≠ A') : g (pivot A) ≠ g (pivot A') := by
  intro he
  apply hne
  apply Subtype.ext
  obtain ⟨_,l,hl⟩ := mem_leftover.mp A.property
  obtain ⟨_,l',hl'⟩ := mem_leftover.mp A'.property
  have hu : pivot A ∈ Cumulant.residual g s l := hl.symm ▸ pivot_mem A
  have hv : pivot A' ∈ Cumulant.residual g s l' := hl'.symm ▸ pivot_mem A'
  have e := (mem_residual.mp hu).2.symm.trans (he.trans (mem_residual.mp hv).2)
  subst l'
  exact hl.symm.trans hl'

theorem cell_card (hs : Separated K B η x r g) (A : Cell g s) : A.val.card ≤ K := by
  obtain ⟨_,l,hl⟩ := mem_leftover.mp A.property
  rw [← hl]
  exact (card_le_card fun i hi => mem_fiber.mpr (mem_residual.mp hi).2).trans (hs.1 l)

def activeSet (k : ℕ) (B η : ℝ) (x : I → LatticeBond) (r : I → ℝ)
    (g : I → I) (s : Finset I) : Finset (Cell g s) :=
  univ.filter fun A => k ≤ radius B η x r A.val

theorem clear (s : Finset I) (hk : 0 < k) (hB : 1 ≤ B) (hs : Separated K B η x r g) :
    Clear (fun A : Cell g s => (x (pivot A)).1) (fun A => radius B η x r A.val)
      (activeSet k B η x r g s) := by
  intro A hA
  have hr := hk.trans_le (mem_filter.mp hA).2
  refine ⟨hr,fun A' hne => ?_⟩
  have h₁ := (radius_le ..).trans (size_gap hB hs A.property (pivot_mem A) (different hne))
  have h₂ := (radius_le ..).trans (size_gap hB hs A'.property (pivot_mem A') (different hne.symm))
  rw [gap_comm] at h₂
  have hr' : 1 ≤ (radius B η x r A.val : ℝ) :=
    by exact_mod_cast (show 1 ≤ radius B η x r A.val from hr)
  rw [dist_eq_norm]
  unfold gap at h₁ h₂
  linarith only [h₁,h₂,hr']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction
end
