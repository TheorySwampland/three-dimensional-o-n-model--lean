module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Definition
public import ONModel3D.StatisticalMechanics.LayerChain.Cube
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyInterior

/-! # A periodic grid with a free transverse section -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Grid

open StatisticalMechanics PhaseDiagram PhaseDiagram.Pressure
open PhaseDiagram.XY.Current (internalBonds mem_internal)


def base (L : ℕ) : Finset Site := LayerChain.face 0 (4 * (L - 1))

abbrev B (L : ℕ) := ↥(base L)
abbrev H (L : ℕ) := ↥(internalBonds (base L))

def u (L : ℕ) (e : H L) : B L := ⟨e.val.1, (mem_internal.mp e.property).1⟩
def v (L : ℕ) (e : H L) : B L := ⟨target e.val, (mem_internal.mp e.property).2⟩

theorem mem_base {L : ℕ} {x : Site} : x ∈ base L ↔ x ∈ box (4 * (L - 1)) ∧ x 0 = 0 :=
  Finset.mem_filter

theorem flat {L : ℕ} (z : B L) : z.val 0 = 0 := (mem_base.mp z.property).2

theorem zero_base (L : ℕ) : (0 : Site) ∈ base L := by
  refine mem_base.mpr ⟨(box_mem_iff _ _).mpr fun i => ?_, rfl⟩
  simp

def dropTime (x : Site) : Site := x - Pi.single 0 (x 0)

def transverse (L : ℕ) (x : Site) : B L :=
  if h : dropTime x ∈ base L then ⟨dropTime x, h⟩ else ⟨0, zero_base L⟩

def site (L : ℕ) (x : Site) : Vertex L (B L) := ((x 0 : ℤ), transverse L x)

def place {L : ℕ} (p : Vertex L (B L)) : Site :=
  p.2.val + Pi.single 0 ((p.1.val : ℤ) - L)

abbrev inside (L : ℕ) := {p : Vertex L (B L) // p.1 ≠ 0}

abbrev insideEdge (L : ℕ) :=
  {e : Edge L (B L) (H L) // (start (u L) e).1 ≠ 0 ∧ (stop (v L) e).1 ≠ 0}

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Grid
end
