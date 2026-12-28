module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Palm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Trim

/-! Indexing the finitely many active ordinary roots by their containing
lattice cell. Inactive roots are assigned zero, so the outer index set
is the deterministic finite table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Mesh.Root (Nets)
open Scaling


variable {N : Nets} {b : Bool} {w : Nets.Sample} {a : Site}
    {n : ℕ} {M L : ℝ} {u : Test} {R : Local.Region u}

def cell (N : Nets) (b : Bool) (w : Nets.Sample) (L : ℝ) (a : Site) :
    Finset (Grid.Net.Index N.k L) :=
  Finset.univ.filter fun j => N.anchor w (b,j.val) = a

theorem mem_cell (N : Nets) (b : Bool) (w : Nets.Sample) (L : ℝ) (a : Site)
    (j : Grid.Net.Index N.k L) :
    j ∈ cell N b w L a ↔ j.val ∈ N.single w a b := by
  simp only [cell, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (N.wide_frame w.1 b).mem_labels.symm

theorem Covers.cell_sum (f : Covers N b w R n M L)
    (ha : a ∈ R.roots (mesh n)) (G : Site → ℝ) :
    (∑ j ∈ cell N b w L a, G j.val) = ∑ i ∈ N.single w a b, G i := by
  refine Finset.sum_bij (fun j _ => j.val) (fun j hj => (mem_cell _ _ _ _ _ j).mp hj)
    (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
  intro i hi
  have fi : Contains N.k M L i := f a ha i hi
  exact ⟨fi.index, (mem_cell _ _ _ _ _ _).mpr hi, rfl⟩

theorem Covers.reindex (f : Covers N b w R n M L)
    (G : Site → Site → ℝ) :
    (∑ a ∈ R.roots (mesh n), ∑ i ∈ N.single w a b, G a i) =
      ∑ j : Grid.Net.Index N.k L,
        if N.anchor w (b,j.val) ∈ R.roots (mesh n) then
          G (N.anchor w (b,j.val)) j.val else 0 := by
  calc
    _ = ∑ a ∈ R.roots (mesh n), ∑ j ∈ cell N b w L a, G a j.val :=
      Finset.sum_congr rfl fun a ha => (f.cell_sum ha (G a)).symm
    _ = _ := by
      simp only [cell, Finset.sum_filter]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq]

def target (N : Nets) (b : Bool) (w : Nets.Sample) (R : Local.Region u)
    (ν : Grid.Law) (z : Spacing → Spacing) (W : Grid.Window) (A h : ℝ) (n : ℕ)
    (x y : Point 2) (L : ℝ) (j : Grid.Net.Index N.k L) : ℝ :=
  let a := N.anchor w (b,j.val)
  if a ∈ R.roots (mesh n) then
    localPair ν W (Grid.heights N.k N.D) N.k n h (depth A h) u a
      (Probe.signalProduct z (mesh n) h x y) (N.cellRecord b a (w,j.val))
  else 0

theorem Covers.target {A h : ℝ} (f : Covers N b w R n (depth A h) L)
    (ν : Grid.Law) (z : Spacing → Spacing) (W : Grid.Window) (x y : Point 2) :
    recorded N b R ν z W A h n x y w =
      ∑ j, Response.Root.target N b w R ν z W A h n x y L j :=
  f.reindex fun a i => localPair ν W (Grid.heights N.k N.D) N.k n h (depth A h) u a
    (Probe.signalProduct z (mesh n) h x y) (N.cellRecord b a (w,i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
