module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Joint.Passage

/-!
# The angular estimate for a complete separating section
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter
open MeasureTheory hiding average
open scoped Topology

namespace Joint

open Construction.WallGate

variable {K : Type} [Fintype K] {Ω Γ : Finset Site}
    {D S T : K → Finset Site} {C : K → ℝ} {β : ℝ}

namespace Layout

variable {A : ℝ} {B P U : Finset Site}
    (L : Layout β A Ω B P U D S T) (hβ : 0 ≤ β) (o : ↥Ω)
    {O : K → Finset Site} (g : Passage Ω D S T O)

include g in
theorem split {F : Table ↥Ω} (hf : Continuous F) (hs : Reads F (region Ω P)) :
    Split (L.channel hβ o) (induced β o Ω) F := by
  have ha := L.agrees hβ o g
  rw [← L.inputs_eq hβ o] at ha
  refine split_of_graph (L.disjoint hβ o) (L.density_eq hβ o) ha ?_ hf
    (hs.away (region_disjoint (L.outer_away g).symm))
  rw [L.outputs_eq hβ o]
  exact region_mono (Finset.biUnion_mono (fun k _ => g.read k))

include g in
theorem angular {d : ℝ} (hd : 0 ≤ d) {F H : Table ↥Ω} (hf : Continuous F)
    (hs : Reads F (region Ω P)) (hh : Continuous H) (hu : Reads H (region Ω (unionOf S)))
    (hb : ∀ z, |H z| ≤ 1) (ht : Separate (L.channel hβ o) (induced β o Ω) F d) :
    average (induced β o Ω) (fun z => F z * H z) ^ 2 ≤
      d * (A ^ 2) ^ Fintype.card K *
        (A ^ Fintype.card (Option K) * average (induced β o B) (fun z => |F z|)) := by
  rw [← L.outputs_eq hβ o] at hu
  refine ((L.split hβ o g hf hs).joint_bound ht hh hu hb).trans ?_
  rw [L.view_cost]
  exact mul_le_mul_of_nonneg_left (L.source_estimate hβ o hf hs) (by positivity)

end Layout

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
