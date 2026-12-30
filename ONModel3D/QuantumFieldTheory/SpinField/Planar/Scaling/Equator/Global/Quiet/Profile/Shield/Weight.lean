module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Shell.Alignment

/-! Cutting a graph with a prescribed field restricts the same field
to both halves. Only a ferromagnetic interaction on the two adjacent
walls is removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield

open NonGaussian MeasureTheory StatisticalMechanics
open Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap Stress.Fixed.Gap.Pressure
open Sphere.Barrier.Shell (inside beyond field_add field_supported inside_mono beyond_anti)

variable {Ω D S : Finset Site} {a : Site → ℝ} {R : ℕ}

def part (D : Finset Site) (a : Site → ℝ) (x : Site) := if x ∈ D then a x else 0

def graph (o : ↥Ω) (D : Finset Site) (a : Site → ℝ) : Reading ↥Ω :=
  induced betaChi o D * field (part D a)

theorem part_nonneg (D : Finset Site) (ha : 0 ≤ a) : 0 ≤ part D a :=
  fun x => ite_nonneg (ha x) le_rfl

theorem part_split (D S : Finset Site) (a : Site → ℝ) :
    part D a = part (D ∩ S) a + part (D \ S) a := by
  funext x
  by_cases hx : x ∈ S <;> simp [part,hx]

theorem graph_ferro (o : ↥Ω) (D : Finset Site) (ha : 0 ≤ a) : Ferro (graph o D a) :=
  Sphere.Barrier.Shell.ferro o D (part_nonneg D ha)

theorem graph_support (o : ↥Ω) (hD : D ⊆ Ω) (a : Site → ℝ) :
    Supported (region Ω D) (graph o D a) :=
  Sphere.Barrier.Shell.weight_supported o hD (Finset.Subset.refl _) fun _ hx => ite_eq_right hx

theorem graph_split (o : ↥Ω) (hD : D ⊆ Ω) (a : Site → ℝ) (hR : 0 < R) :
    ∃ Z : Reading ↥Ω, Ferro Z ∧ Supported (region Ω (cubeWall R ∪ cubeWall (R+1))) Z ∧
      graph o D a = graph o (D ∩ box R) a * graph o (D \ box R) a * Z := by
  obtain ⟨Z,hZ,hs,he⟩ := Sphere.Barrier.Cut.split o hD hR
  refine ⟨Z,hZ,hs,?_⟩
  rw [graph,he,part_split D (box R),field_add,graph,graph]
  ac_rfl

theorem graph_inside (o : ↥Ω) (hD : D ⊆ Ω) (ha : 0 ≤ a) (hR : 0 < R) :
    ∃ Z : Reading ↥Ω, Ferro Z ∧ Supported (inside Ω (R+1)) Z ∧
      graph o D a = graph o (D \ box R) a * Z := by
  obtain ⟨Z,hZ,hs,he⟩ := Sphere.Barrier.Cut.inside o hD hR
  have hh : Supported (inside Ω (R+1)) (field (Ω := Ω) (part (D ∩ box R) a)) :=
    (field_supported Ω (H := D ∩ box R) (a := part (D ∩ box R) a)
      (fun _ hx => ite_eq_right hx)).mono
        (region_mono (Finset.inter_subset_right.trans (Critical.Cut.box_subset (by omega))))
  refine ⟨Z * field (part (D ∩ box R) a),hZ.mul (field_ferro (part_nonneg _ ha)),
    Sphere.Barrier.Angle.product hs hh,?_⟩
  rw [graph,he,part_split D (box R),field_add,graph]
  ac_rfl

theorem graph_outside (o : ↥Ω) (hD : D ⊆ Ω) (ha : 0 ≤ a) (hR : 0 < R) :
    ∃ Z : Reading ↥Ω, Ferro Z ∧ Supported (beyond Ω (R-1)) Z ∧
      graph o D a = graph o (D ∩ box R) a * Z := by
  obtain ⟨Z,hZ,hs,he⟩ := Sphere.Barrier.Cut.outside o hD hR
  have hh : Supported (beyond Ω (R-1)) (field (Ω := Ω) (part (D \ box R) a)) := by
    refine Sphere.Barrier.Shell.field_beyond Ω fun x hx => ite_eq_right ?_
    exact fun he => (Finset.mem_sdiff.mp he).2 (Critical.Cut.box_subset (by omega) hx)
  refine ⟨Z * field (part (D \ box R) a),hZ.mul (field_ferro (part_nonneg _ ha)),
    Sphere.Barrier.Angle.product hs hh,?_⟩
  rw [graph,he,part_split D (box R),field_add,graph]
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield
end
