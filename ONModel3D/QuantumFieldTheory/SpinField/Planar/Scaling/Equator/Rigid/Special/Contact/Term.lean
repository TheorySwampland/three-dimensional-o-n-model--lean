module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Flow

/-! A fixed macroscopic exterior cutoff and a disjoint hole around
each spin. The tensor on a boundary is still in lattice units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole

open Critical NonGaussian QFTInfra.Foundation Stress.Fixed.Construction
open Selection.Observation.Estimate
open Discrete (Raw moment vector)
open Ward.Detector (point)
open Trace (Motion)

variable {n : ℕ}

def mask (L m : ℕ) (x : Fin n → Site) (y : Site) : ℝ :=
  Contact.cut L y - ∑ k, Contact.cut m (y - x k)

def localField (q : Motion) (a : Spacing) (p : Point 2) : Fin 3 → Site → ℝ :=
  match q with
  | .dilation => linear a
  | .special => increment a p

def shell (ν : Mesh.Grid.Law) (a : Spacing) (U : Raw) (l : Fin n → Fin 2)
    (x : Fin n → Site) (m : ℕ) (c : Site) (f : Fin 3 → Site → ℝ) : ℝ :=
  ∑ z ∈ offsets m, ∑ j, ∑ i, kernel a m f i j z *
    moment ν l x (fun ω => U ω i j) (c+z)

def exterior (ν : Mesh.Grid.Law) (q : Motion) (a : Spacing) (U : Raw)
    (l : Fin n → Fin 2) (x : Fin n → Site) (L : ℕ) :=
  shell ν a U l x L 0 (localField q a 0)

def interior (ν : Mesh.Grid.Law) (q : Motion) (a : Spacing) (U : Raw)
    (l : Fin n → Fin 2) (x : Fin n → Site) (m : ℕ) :=
  ∑ k, shell ν a U l x m (x k) (localField q a (point a (x k)))

def bulk (ν : Mesh.Grid.Law) (q : Motion) (a : Spacing) (U : Raw)
    (l : Fin n → Fin 2) (x : Fin n → Site) (L m H r : ℕ) : ℝ :=
  a.val^3 * ∑ y ∈ box (2*L), ∑ j, mask L m x y *
    (q.field (point a y) j - flow H r x (marks q a x) j y) * moment ν l x (vector a U j) y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole
end
