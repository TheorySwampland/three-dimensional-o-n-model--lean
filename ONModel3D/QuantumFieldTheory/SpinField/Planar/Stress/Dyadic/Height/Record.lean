module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Priority
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Nets

/-! # Recording the root of one of two reporting grids

Only the selected side changes coordinates. Its first entry becomes
the physical offset of the chosen center and its two random tables
are reindexed relative to the chosen label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

variable (N : Nets)

def record (b : Bool) (p : Sample × Label) : Sample :=
  let r := Height.record N.k N.D (N.frame p.1.1 b) (side p.1 b,p.2.2)
  if b then (p.1.1,p.1.2.1,r) else (p.1.1,r,p.1.2.2)

theorem record_group (b : Bool) (ω : Sample) (i : Label) :
    (N.record b (ω,i)).1 = ω.1 := by cases b <;> rfl

theorem record_side (b : Bool) (ω : Sample) (i : Label) :
    side (N.record b (ω,i)) b =
      Height.record N.k N.D (N.frame ω.1 b) (side ω b,i.2) := by cases b <;> rfl

theorem record_other (b : Bool) (ω : Sample) (i : Label) :
    side (N.record b (ω,i)) (!b) = side ω (!b) := by cases b <;> rfl

theorem record_offset (b : Bool) (ω : Sample) (i : Site) :
    (side (N.record b (ω,(b,i))) b).1.1 = N.point ω (b,i) := by
  rw [record_side]
  rfl

theorem record_height (b : Bool) (ω : Sample) (i j : Site) :
    N.height (N.record b (ω,(b,i))) (b,j) = N.height ω (b,i+j) := by
  simp only [height, record_side]
  exact Height.record_level N.k N.D (N.frame ω.1 b) (side ω b,i) j

theorem record_priority (b : Bool) (ω : Sample) (i j : Site) :
    priority (N.record b (ω,(b,i))) (b,j) = priority ω (b,i+j) := by
  simp only [priority, record_side]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
