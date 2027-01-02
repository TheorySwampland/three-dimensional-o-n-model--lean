module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Branch.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Branch.Cost

/-! The exact decomposition keeps the unexamined exterior active. Only the attached positions are differenced and their immediate boundary is deleted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Branch

open Finset
open Shield.Frontier.Letter (Attached)
open scoped Classical

variable {N : Site → Finset Site} {L R V S A : Finset Site}

def collar (N : Site → Finset Site) (L R V A : Finset Site) :=
  (V \ R) ∩ rim N L A

def term (N : Site → Finset Site) (L R V : Finset Site) (f : Finset Site → ℝ)
    (A : Finset Site) :=
  difference f (V \ (A ∪ collar N L R V A)) A

theorem separate (N : Site → Finset Site) (L R V A : Finset Site) :
    Disjoint A (collar N L R V A) :=
  disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (mem_inter.mp hj).2).2 hi

theorem unchanged (hR : R ⊆ V) (hA : A ⊆ V \ R) (N : Site → Finset Site) (L : Finset Site) :
    R ∪ remote N L (V \ R) A = V \ (A ∪ collar N L R V A) := by
  ext i
  by_cases hr : i ∈ R
  · have ha : i ∉ A := fun h => (mem_sdiff.mp (hA h)).2 hr
    simp [remote,collar,hr,hR hr,ha]
  by_cases hv : i ∈ V <;> simp [remote,collar,hr,hv]

theorem partition (N : Site → Finset Site) (L : Finset Site) (hR : R ⊆ V)
    (f : Finset Site → ℝ) :
    f V = ∑ A ∈ groups N L (V \ R), term N L R V f A := by
  have hr : (∑ Y ∈ (V \ R).powerset, difference f R Y) = f V := by
    rw [recover,union_sdiff_of_subset hR]
  refine hr.symm.trans ?_
  have hm : ∀ Y ∈ (V \ R).powerset, core N L Y ∈ groups N L (V \ R) :=
    fun Y hY => mem_groups.mpr ⟨(core_subset N L Y).trans (mem_powerset.mp hY),
      core_attached N L Y⟩
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun A hA => ?_
  rw [fiber hA (difference f R),recombine f R (remote_disjoint ..),
    unchanged hR (mem_groups.mp hA).1]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Branch
end
