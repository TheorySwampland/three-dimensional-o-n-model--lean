module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Orthogonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Relabel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Order

/-! Two report grids with independent phases, order marks and height
layers and one common orthogonal motion. Values of the marks are
carried with their report labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

/-- Both meshes use the same number of channels per nominal spacing.
The cutoff width is in lattice units. -/
structure Nets where
  k : ℕ
  hk : 4 ≤ (k : ℝ)
  D : ℝ
  length : Bool → ℝ
  wide : ∀ b, 4 * (k : ℝ) ≤ length b
  width : ℝ
  covers : ∀ b, length b ≤ width

namespace Nets

abbrev Sample := SpinGroup 3 × Height.Ordered × Height.Ordered
abbrev Label := Bool × Site

def law : ProbabilityMeasure Sample :=
  (uniformGroup 3).prod (Height.orderedLaw.prod Height.orderedLaw)

def side (ω : Sample) (b : Bool) : Height.Ordered :=
  if b then ω.2.2 else ω.2.1

def priority (ω : Sample) (i : Label) : ℝ :=
  ((side ω i.1).2 i.2).val

variable (N : Nets)

theorem k_pos : 0 < N.k := by
  have h := N.hk
  exact_mod_cast (by linarith : 0 < (N.k : ℝ))

theorem length_four (b : Bool) : 4 ≤ N.length b := by linarith [N.wide b,N.hk]

theorem length_pos (b : Bool) : 0 < N.length b := by linarith [N.length_four b]

theorem width_four : 4 ≤ N.width := (N.length_four false).trans (N.covers _)

def frame (g : SpinGroup 3) (b : Bool) : Frame :=
  Frame.net N.k (N.length b) N.k_pos (N.length_pos b) g

theorem wide_frame (g : SpinGroup 3) (b : Bool) : (N.frame g b).Wide :=
  Frame.net_wide N.k_pos (N.length_pos b) g (N.wide b)

def point (ω : Sample) (i : Label) : Point 2 :=
  (N.frame ω.1 i.1).position (side ω i.1).1.1 i.2

def anchor (ω : Sample) (i : Label) : Site := nearest (N.point ω i)

def height (ω : Sample) (i : Label) : ℝ :=
  Height.level N.k N.D (side ω i.1).1.2 i.2

def tag (b : Bool) : Site ↪ Label := ⟨fun i => (b,i),fun _ _ h => congrArg Prod.snd h⟩

def single (ω : Sample) (u : Site) (b : Bool) : Finset Site :=
  (N.frame ω.1 b).cellLabels (side ω b).1.1 u

def labels (ω : Sample) (u : Site) : Finset Label :=
  Finset.univ.biUnion fun b => (N.single ω u b).map (tag b)

theorem mem_labels (ω : Sample) (u : Site) (i : Label) :
    i ∈ N.labels ω u ↔ N.anchor ω i = u := by
  rw [labels,Finset.mem_biUnion]
  constructor
  · rintro ⟨b,_,hb⟩
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb
    exact (N.wide_frame ω.1 b).mem_labels.mp hj
  · intro hi
    refine ⟨i.1,Finset.mem_univ _,Finset.mem_map.mpr ⟨i.2,?_,rfl⟩⟩
    exact (N.wide_frame ω.1 i.1).mem_labels.mpr hi

theorem select_labels (ω : Sample) (u : Site) (b : Bool) :
    (N.labels ω u).filter (fun i => i.1 = b) = (N.single ω u b).map (tag b) := by
  ext i
  rw [Finset.mem_filter,mem_labels, Finset.mem_map]
  constructor
  · rintro ⟨hi,rfl⟩
    exact ⟨i.2,(N.wide_frame ω.1 i.1).mem_labels.mpr hi,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨(N.wide_frame ω.1 b).mem_labels.mp hj,rfl⟩

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
