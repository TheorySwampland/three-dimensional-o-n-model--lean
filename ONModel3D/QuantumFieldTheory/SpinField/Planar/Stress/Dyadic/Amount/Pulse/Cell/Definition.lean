module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Plateau

/-! The rows of the matrix from lattice spins to the zero-velocity
reports. Every row is attached to one sensor. Half-open grid cells
assign each lattice spin to exactly one sensor of either colour. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open Critical StatisticalMechanics NonGaussian

namespace Pulse.Cell

variable {N : Nets} {r : ℕ} {ω : Nets.Sample} {i : Nets.Label} {x : Site}

def sites (N : Nets) (r : ℕ) (ω : Nets.Sample) (i : Nets.Label) : Finset Site :=
  (box r).filter fun x => Block.nearestSite N ω i.1 x = i.2

def Full (N : Nets) (r : ℕ) (ω : Nets.Sample) (i : Nets.Label) : Prop :=
  ∀ x : Site, Block.nearestSite N ω i.1 x = i.2 → x ∈ box r

theorem mem_sites : x ∈ sites N r ω i ↔
    x ∈ box r ∧ Block.nearestSite N ω i.1 x = i.2 :=
  Finset.mem_filter

theorem full_of_le
    (h : ‖N.point ω i‖ + N.length i.1 / N.k ≤ r) : Full N r ω i := by
  intro x hx
  have hu := Block.nearestSite_bound N ω i.1 x
  rw [hx,Prod.mk.eta] at hu
  rw [mem_box_norm,← Grid.norm_embed]
  exact (norm_le_norm_sub_add (Grid.embed x) (N.point ω i)).trans (by linarith)

theorem disjoint {j : Nets.Label} (h : i.1 = j.1) (hne : i ≠ j) :
    Disjoint (sites N r ω i) (sites N r ω j) := by
  refine Finset.disjoint_left.mpr fun x hx hy => hne (Prod.ext h ?_)
  have hi := (mem_sites.mp hx).2
  rw [h] at hi
  exact hi.symm.trans (mem_sites.mp hy).2

def spacing (N : Nets) (i : Nets.Label) : ℝ :=
  N.length i.1 / N.k

theorem spacing_pos (N : Nets) (i : Nets.Label) : 0 < spacing N i :=
  div_pos (N.length_pos _) (Nat.cast_pos.mpr N.k_pos)

def density (N : Nets) (ω : Nets.Sample) (i : Nets.Label) (y : Point 2) : ℝ :=
  (Grid.Window.standard N.k N.hk).profile N.k none ω.1
    ((N.k / N.length i.1) • (y - N.point ω i))

def phi (N : Nets) (ω : Nets.Sample) (i : Nets.Label) (x : Site) : ℝ :=
  (Real.sqrt (spacing N i ^ 3))⁻¹ *
    ∫ t in Response.Cell.cube, density N ω i (Grid.embed x + t)

theorem density_nonneg (N : Nets) (ω : Nets.Sample) (i : Nets.Label) (y : Point 2) :
    0 ≤ density N ω i y :=
  Grid.Window.standard_nonneg _ _ _

theorem phi_nonneg (N : Nets) (ω : Nets.Sample) (i : Nets.Label) (x : Site) :
    0 ≤ phi N ω i x :=
  mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (integral_nonneg (fun _ => density_nonneg _ _ _ _))

end Pulse.Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
