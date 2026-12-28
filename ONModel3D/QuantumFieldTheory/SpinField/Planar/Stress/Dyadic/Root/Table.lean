module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Covariance

/-! The same report table is used for every subplan around a fixed
old root. All positions and translational derivatives are measured in
that root's units. The angle derivatives do not change units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

namespace Nets

variable (N : Nets)

def factor (i j : Label) (b : Posterior.Axis) : ℝ :=
  if b.1 = 0 then N.length i.1 / N.length j.1 else 1

theorem factor_same {i j : Label} (he : j.1 = i.1) (b : Posterior.Axis) :
    N.factor i j b = 1 := by
  simp only [factor,he,div_self (N.length_pos i.1).ne',ite_self]

def readChannel (W : Grid.Window) (ν : Grid.Law) (ω : Sample) (i j : Label)
    (b : Option Posterior.Axis) (a : Fin 2) : Observable :=
  W.channel ν N.reach N.k (N.length j.1) ω.1 (N.height ω j)
    (N.point ω j - embed (N.anchor ω i)) b a

def table (W : Grid.Window) (ν : Grid.Law) (ω : Sample) (i : Label)
    (S : Finset Label) (hi : i ∈ S) : Grid.Table ↥S where
  root := ⟨i,hi⟩
  pos j := (N.length i.1)⁻¹ • (N.point ω j - N.point ω i)
  signal u := N.readChannel W ν ω i u.1 none u.2
  velocity j b a := N.factor i j b • N.readChannel W ν ω i j (some b) a

/-- A root not yet created contributes zero. A present root is centered
for its own plan before shifting back to its anchor. -/
def read (W : Grid.Window) (ν : Grid.Law) (p : Part) (ω : Sample)
    (i : Label) (S : Finset Label) : Observable :=
  if hi : i ∈ S then
    fun σ => Grid.centered ν (Grid.root ν (N.depth i.1) p (N.table W ν ω i S hi))
      (moveSpin (N.anchor ω i) σ)
  else 0

def overlay (W : Grid.Window) (ν : Grid.Law) (p : Part) : Overlay Sample Label where
  anchor := N.anchor
  labels := N.labels
  mem := N.mem_labels
  color := Prod.fst
  rank := priority
  table := N.cut
  read := N.read W ν p

variable (W : Grid.Window) (ν : Grid.Law) (p : Part)

theorem inactive (ω : Sample) : (N.overlay W ν p).Inactive ω := by
  intro i S hi
  exact dite_eq_right hi

theorem localize {r : ℕ} (hr : N.reach ≤ r) (ω : Sample) :
    (N.overlay W ν p).Local r ω := by
  intro i j hj
  exact Critical.Cut.box_subset hr (N.near (N.mem_cut.mp hj))

theorem ordered {r : ℕ} (hr : N.reach ≤ r) (b : Bool) :
    ∀ᵐ ω ∂law.toMeasure, ((N.overlay W ν p).update b).Ordered r ω :=
  distinct.mono fun ω hd => (N.localize W ν p hr ω).ordered hd b

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
