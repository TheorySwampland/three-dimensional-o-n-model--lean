module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Delete.Independent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Tube.Lattice
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyInterior

/-!
# Removing the bonds that leave a finite set

All graphs are represented by weights on the same ambient angle space.
In particular a graph with a prescribed list of bonds removed has the
same variables as the original graph.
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

def cut (B : Finset Site) : Finset LatticeBond := incidentBonds B \ internalBonds B

theorem cut_subset (h : neighborhood B ⊆ Ω) : cut B ⊆ internalBonds Ω :=
  fun _ he => mem_internal.mpr
    ⟨h (endpoints_mem (Finset.mem_sdiff.mp he).1).1, h (endpoints_mem (Finset.mem_sdiff.mp he).1).2⟩

theorem graph_pos (β : ℝ) (o : ↥Ω) (D : Finset LatticeBond) :
    Positive (Tube.weight β o D) := positive_graph _ _ _

theorem remove_weight (h : E ⊆ D) (β : ℝ) (o : ↥Ω) (z : ↥Ω → Circle) :
    Tube.weight β o (D \ E) z = Tube.weight (-β) o E z * Tube.weight β o D z := by
  have he : Tube.coupling β Ω (D \ E) = Tube.coupling (-β) Ω E + Tube.coupling β Ω D := by
    funext e
    by_cases hh : e.val ∈ E
    · simp [Tube.coupling, hh, h hh]
    · simp [Tube.coupling, hh]
  rw [Tube.weight, he, graphWeight_add]
  rfl

theorem weight_reads (hD : D ⊆ internalBonds Ω) (hS : D ⊆ internalBonds S)
    (β : ℝ) (o : ↥Ω) : Reads (Tube.weight β o D) (region Ω S) := by
  intro z w he
  refine graphWeight_congr _ _ _ fun e hn => ?_
  have hd : e.val ∈ D := by_contra fun h => hn (ite_eq_right h)
  have hm := mem_internal.mp (hD hd)
  have hr := mem_internal.mp (hS hd)
  refine ⟨he _ ?_, he _ ?_⟩
  · simpa only [first, index, mem_region, dite_eq_left hm.1] using hr.1
  · simpa only [last, index, mem_region, dite_eq_left hm.2] using hr.2

theorem cut_weight (hB : internalBonds B ⊆ D) (β : ℝ) (o : ↥Ω) (z : ↥Ω → Circle) :
    Tube.weight β o (D \ cut B) z =
      induced β o B z * Tube.weight β o (D \ incidentBonds B) z := by
  have he : Tube.coupling β Ω (D \ cut B) = Tube.coupling β Ω (internalBonds B) +
      Tube.coupling β Ω (D \ incidentBonds B) := by
    funext e
    by_cases hi : e.val ∈ internalBonds B
    · have hu : e.val ∈ incidentBonds B :=
        mem_incident.mpr (Or.inl (mem_internal.mp hi).1)
      simp [Tube.coupling, cut, hi, hB hi, hu]
    · simp [Tube.coupling, cut, hi]
  rw [Tube.weight, he, graphWeight_add, ← Tube.weight_internal]
  rfl

theorem after_cut (hD : D ⊆ internalBonds Ω) (hB : B ⊆ Ω) (hi : internalBonds B ⊆ D)
    (β : ℝ) (o : ↥Ω) {F G : Table ↥Ω} (hf : Continuous F) (hg : Continuous G)
    (hs : Reads F (region Ω B)) (hu : Away G (region Ω B)) :
    average (Tube.weight β o (D \ cut B)) (fun z => F z * G z) =
      average (induced β o B) F * average (Tube.weight β o (D \ cut B)) G := by
  refine independent (positive_graph _ _ _) (graph_pos _ _ _).cont (cut_weight hi β o)
    (induced_depends β o hB) ?_ hf hg hs hu
  have he : D \ incidentBonds B ⊆ internalBonds (Ω \ B) := by
    intro e he
    obtain ⟨h, hn⟩ := Finset.mem_sdiff.mp he
    have hh := mem_internal.mp (hD h)
    rw [mem_incident] at hn
    exact mem_internal.mpr ⟨Finset.mem_sdiff.mpr ⟨hh.1, fun h => hn (.inl h)⟩,
      Finset.mem_sdiff.mpr ⟨hh.2, fun h => hn (.inr h)⟩⟩
  exact (weight_reads (Finset.sdiff_subset.trans hD) he β o).away
    (region_disjoint Finset.sdiff_disjoint)

end Delete

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
