module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Rewire.Cube
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! The recorded annulus ends one layer before the test wall. Its nearer
rim faces the restored exterior in one experiment and the filled hole
in the other. Their geometric conditions use the rounded radii directly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Rewire

open Critical StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction (cubeWall)
open Exclusion.Delete.Single (Layout Front)
open XY.Current (internalBonds mem_internal)

variable {d r R n : ℕ} {D S U : Finset Site}

def annulus (r R : ℕ) : Finset Site := box R \ box r

theorem sub {d r R n : ℕ} (hd : d ≤ r) (hn : R ≤ n) : annulus r R ⊆ annulus d n :=
  Finset.sdiff_subset_sdiff (Cut.box_subset hn) (Cut.box_subset hd)

theorem rim {s : ℕ} (hl : r < s) (hr : s ≤ R) : cubeWall s ⊆ annulus r R :=
  Finset.sdiff_subset_sdiff (Cut.box_subset hr) (Cut.box_subset (by omega))

theorem disjoint {r s : ℕ} (h : r < s) : Disjoint (cubeWall r) (cubeWall s) :=
  Finset.disjoint_left.mpr fun _ hx hy =>
    (Finset.mem_sdiff.mp hy).2 (Cut.box_subset (by omega) (Finset.mem_sdiff.mp hx).1)

theorem front_in (r n : ℕ) : Front (box n) (annulus r n) (cubeWall (r+1)) := by
  intro e he hc
  obtain ⟨hx,hy⟩ := mem_internal.mp he
  rw [cubeWall, Nat.add_sub_cancel]
  constructor
  · intro h
    have hi : e ∈ incidentBonds (box r) :=
      mem_incident.mpr (.inr (of_not_not fun f => hc ⟨h, Finset.mem_sdiff.mpr ⟨hy, f⟩⟩))
    exact Finset.mem_sdiff.mpr ⟨Activation.neighborhood_box _ (endpoints_mem hi).1,
      (Finset.mem_sdiff.mp h).2⟩
  · intro h
    have hi : e ∈ incidentBonds (box r) :=
      mem_incident.mpr (.inl (of_not_not fun f => hc ⟨Finset.mem_sdiff.mpr ⟨hx, f⟩, h⟩))
    exact Finset.mem_sdiff.mpr ⟨Activation.neighborhood_box _ (endpoints_mem hi).2,
      (Finset.mem_sdiff.mp h).2⟩

theorem front_out (hR : 0 < R) (d n : ℕ) :
    Front (annulus d n) (annulus d R) (cubeWall R) := by
  intro e he hc
  obtain ⟨hx,hy⟩ := mem_internal.mp he
  have hu : neighborhood (box (R-1)) ⊆ box R :=
    (Activation.neighborhood_box _).trans (Cut.box_subset (by omega))
  constructor
  · intro h
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h).1, fun ha => hc ⟨h, ?_⟩⟩
    have hi : e ∈ incidentBonds (box (R-1)) := mem_incident.mpr (.inl ha)
    exact Finset.mem_sdiff.mpr ⟨hu (endpoints_mem hi).2, (Finset.mem_sdiff.mp hy).2⟩
  · intro h
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h).1, fun ha => hc ⟨?_, h⟩⟩
    have hi : e ∈ incidentBonds (box (R-1)) := mem_incident.mpr (.inr ha)
    exact Finset.mem_sdiff.mpr ⟨hu (endpoints_mem hi).1, (Finset.mem_sdiff.mp hx).2⟩

private theorem layout (hs : S ⊆ D) (hu : U ⊆ S) (hf : Front D S (cubeWall r))
    (hr : cubeWall r ⊆ S) (hd : Disjoint U (cubeWall r)) :
    Layout S D U (cubeWall r) := by
  refine ⟨hs, hu, hr, hd, ?_⟩
  intro e he hn
  exact hf e he (mt mem_internal.mpr hn)

theorem outer_layout (hd : d ≤ r) (h : r+1 < R) :
    Layout (annulus r R) (annulus d R) (cubeWall R) (cubeWall (r+1)) := by
  refine layout (sub hd le_rfl) (rim (by omega) le_rfl) ?_ (rim (by omega) h.le)
    (disjoint h).symm
  exact fun e he => front_in r R e (XY.Current.internal_mono Finset.sdiff_subset he)

theorem inner_layout (h : r+1 < R) (hn : R ≤ n) :
    Layout (annulus r R) (annulus r n) (cubeWall (r+1)) (cubeWall R) :=
  layout (sub le_rfl hn) (rim (by omega) h.le) (front_out (by omega) r n)
    (rim (by omega) le_rfl) (disjoint h)

theorem outer_wall (hd : d < r) (h : r ≤ R) :
    cubeWall r ⊆ annulus d R \ annulus r R :=
  fun _ hx => Finset.mem_sdiff.mpr ⟨rim hd h hx,
    fun he => (Finset.mem_sdiff.mp he).2 (Finset.mem_sdiff.mp hx).1⟩

theorem inner_wall (h : r < R) (hn : R ≤ n) :
    cubeWall R ⊆ annulus r n \ annulus r (R-1) :=
  fun _ hx => Finset.mem_sdiff.mpr ⟨rim h hn hx,
    fun he => (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp he).1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Rewire
end
