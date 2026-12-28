module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Delete.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Delete.Bound

/-!
# The unchanged kernel inside a fixed wall
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter
open MeasureTheory hiding average
open scoped Topology

namespace Delete

open Joint

open Critical NonGaussian Construction Construction.WallGate
open XY.Current (internalBonds mem_internal internal_mono)

variable {Ω A B S T : Finset Site} {D E : Finset LatticeBond}
    {β C : ℝ} {o : ↥Ω}

theorem agrees_inside (β : ℝ) (o : ↥Ω) (hD : D ⊆ internalBonds Ω) (hE : E ⊆ D)
    (hd : Disjoint B T) (ha : neighborhood B ⊆ B ∪ T)
    (hs : internalBonds (B ∪ T) ⊆ E) :
    Agree (first o) (last o) (Tube.coupling β Ω D) (Tube.coupling β Ω E)
      (region Ω B) (region Ω T) := by
  have hm (e : ↥(incidentBonds Ω)) (h : e.val ∈ D)
      (he : first o e ∈ region Ω B ∨ last o e ∈ region Ω B) :
      e.val ∈ internalBonds (B ∪ T) := by
    obtain ⟨hx, hy⟩ := mem_internal.mp (hD h)
    simp only [first, last, index, mem_region, dite_eq_left hx, dite_eq_left hy] at he
    have hu := endpoints_mem (mem_incident.mpr he)
    exact mem_internal.mpr ⟨ha hu.1, ha hu.2⟩
  refine ⟨region_disjoint hd, fun e he => ?_, fun e he hn => ?_⟩
  · by_cases h : e.val ∈ D
    · simp only [Tube.coupling, ite_eq_left h, ite_eq_left (hs (hm e h he))]
    · simp only [Tube.coupling, ite_eq_right h, ite_eq_right (mt (@hE _) h)]
  · have h : e.val ∈ D := by_contra fun h => hn (ite_eq_right h)
    obtain ⟨hx, hy⟩ := mem_internal.mp (hD h)
    rw [← region_union]
    simpa only [first, last, index, mem_region, dite_eq_left hx, dite_eq_left hy]
      using mem_internal.mp (hm e h he)

end Delete

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
