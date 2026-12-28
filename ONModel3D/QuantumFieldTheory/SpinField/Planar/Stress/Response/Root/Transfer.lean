module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Initial

/-! Transfer of the exact physical chain response to the linear
tensor contraction and its two centered error terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Scaling


variable {ν : Grid.Law} {S : LatticeFamily} {u : Test} {k n : ℕ} {A h : ℝ}

theorem Scale.total_expansion (s : Scale n A h)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (R : Local.Region u) (z : Spacing → Spacing)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k : ℝ)) :
    total R ν z W H k A h n =
      Smoothing.response ν z (Mesh.physical (Grid.Net.reading W ν H k)
        (fun _ => h) A) n u h +
      R.total ν z n h (correctionArray ν W H k A u Flux.quadratic h n) +
      R.total ν z n h (correctionArray ν W H k A u Flux.remainder h n) := by
  obtain ⟨C, hv⟩ := Flux.regular_stream u
  rw [← linear_total R]
  simp only [total, Local.Region.total, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hi := linear_memLp hν W H hk s.positive s.spacing s.length s.depth u x
  have hj := (s.quadratic hν W H hk hv x).1.box.memLp
  have ht := (s.remainder hν W H hk hv x).1.box.memLp
  rw [full_expansion hν W H hk s.positive s.spacing s.length s.depth s.small,
    packet_add hν hS (hi.add hj) ht, packet_add hν hS hi hj, mul_add, mul_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
