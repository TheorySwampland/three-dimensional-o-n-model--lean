module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Order
import Mathlib.Tactic.Ring

/-! An exact four-term identity for the error of splitting an
interval. It uses only the cyclic order of the disk orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow

open Real Set

variable {z : ℝ × ℝ} {d s t b : ℝ}

def defect (F : Set ℂ → ℝ) (A B : Set ℂ) := F A+F B-F (A ∪ B)-F (A ∩ B)

theorem upper_union (hb : s ≤ b) (ht : b ≤ t) :
    upper z d s b ∪ upper z d b t = upper z d s t := by
  ext y
  constructor
  · rintro (⟨u,hu,hy⟩ | ⟨u,hu,hy⟩)
    · exact ⟨u,⟨hu.1,hu.2.trans ht⟩,hy⟩
    exact ⟨u,⟨hb.trans hu.1,hu.2⟩,hy⟩
  rintro ⟨u,hu,hy⟩
  exact (le_total u b).imp (fun h => ⟨u,⟨hu.1,h⟩,hy⟩) (fun h => ⟨u,⟨h,hu.2⟩,hy⟩)

theorem lower_inter (hb : s ≤ b) (ht : b ≤ t) :
    lower z d s b ∩ lower z d b t = lower z d s t := by
  ext y
  constructor
  · intro hh u hu
    exact (le_total u b).elim (fun h => hh.1 u ⟨hu.1,h⟩) (fun h => hh.2 u ⟨h,hu.2⟩)
  intro hh
  exact ⟨fun u hu => hh u ⟨hu.1,hu.2.trans ht⟩,fun u hu => hh u ⟨hb.trans hu.1,hu.2⟩⟩

theorem split (F : Set ℂ → ℝ) (hb : s ≤ b) (ht : b ≤ t)
    (hm : b-s = t-b) (hu : t-b ∈ Ioc 0 π) :
    budget F z d s t - budget F z d s b - budget F z d b t =
      -defect F (upper z d s b) (upper z d b t) +
      defect F (lower z d s b) (lower z d b t) +
      defect F (join z d s b) (join z d b t) -
      defect F (cap z d b) (join z d s t) := by
  have he : join z d s b ∪ join z d b t = cap z d b ∪ join z d s t := by
    unfold join
    ext
    simp only [mem_union]
    tauto
  unfold budget defect
  rw [upper_union hb ht,lower_inter hb ht,overlaps hb ht hm hu,inside hb ht hm hu,he]
  ring

theorem end_error (F : Set ℂ → ℝ) (z : ℝ × ℝ) (d s t : ℝ) :
    budget F z d s t - rise F z d s t =
      (F (upper z d s t) - F (join z d s t)) -
      (F (lower z d s t) - F (cap z d s ∩ cap z d t)) +
      defect F (cap z d s) (cap z d t) := by
  unfold budget rise join defect
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow
end
