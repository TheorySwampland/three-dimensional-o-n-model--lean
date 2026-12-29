module

public import ONModel3D.StatisticalMechanics.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Definition
public import ONModel3D.StatisticalMechanics.FiniteVolume

/-! Logarithms of partition functions with the true spins outside.
Each lattice box is bounded by six faces of spins. The corner
combination compares eight boxes with common far faces. Its average
over reflections and three independent shifts of the cell is the
zero-field reading of one cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open MeasureTheory StatisticalMechanics NonGaussian
local notation "Ω" => SpinConfiguration 2

/-- All bonds with an end in B count, the spins outside B are those of σ. -/
def logZ (B : Finset Site) (σ : Ω) : ℝ :=
  Real.log (∫ η, weight betaChi B (fun x => (σ x).val) η ∂reference 2 B)

/-- The combination which removes A and C separately and then both. -/
def mixed (B A C : Finset Site) (σ : Ω) : ℝ :=
  logZ B σ - logZ (B \ A) σ - logZ (B \ C) σ + logZ (B \ (A ∪ C)) σ

/-- Lattice points strictly between two corners. -/
def cuboid (a b : Site) : Finset Site := Fintype.piFinset fun j => Finset.Ioo (a j) (b j)

/-- One edge of the box over the cell from l to l+s. The far end lies at
distance 2s in the direction e, the near end moves by s with h. -/
def edge (s : ℕ) (e h : Bool) (l : ℤ) : ℤ × ℤ :=
  if e then (l + (if h then s else 0),l + 2*s) else (l - s,l + s - (if h then s else 0))

/-- The corner combination of the cell with lower corner l. -/
def corner (s : ℕ) (e : Fin 3 → Bool) (l : Site) (σ : Ω) : ℝ :=
  ∑ h : Fin 3 → Bool, (∏ j, if h j then (-1:ℝ) else 1) *
    logZ (cuboid (fun j => (edge s (e j) (h j) (l j)).1) fun j => (edge s (e j) (h j) (l j)).2) σ

/-- Lower corner of a cell of width 2m+1 centred at a lattice point up to
half a step, moved by three shifts. -/
def start (m : ℕ) (g : Fin 3 → Bool) (u v w : ↥(box m)) : Site :=
  fun j => -(m:ℤ) - (if g j then 1 else 0) + u.val j + v.val j + w.val j

/-- The averaged corner reading of the cell of width 2m+1 at the origin. -/
def reading (m : ℕ) (σ : Ω) : ℝ :=
  (64 * ((box m).card:ℝ)^3)⁻¹ * ∑ e : Fin 3 → Bool, ∑ g : Fin 3 → Bool,
    ∑ u : ↥(box m), ∑ v : ↥(box m), ∑ w : ↥(box m), corner (2*m+1) e (start m g u v w) σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
