module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Local.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Contraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Unit

/-! Physical weights on the actual centered net. In lattice coordinates
the cell displacement is a uniform root offset. In physical coordinates
it is divided by the inverse mesh n. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Grid (Marks)
open Scaling


variable {ν : Grid.Law} {k n : ℕ} {h M : ℝ}

def displacement (H : Marks) (n : ℕ) (t : Grid.Net.Public H) : Point 2 :=
  (mesh n).val • Mesh.Root.offset t.1

theorem measurable_displacement (H : Marks) (n : ℕ) :
    Measurable (displacement H n) :=
  (Mesh.Root.measurable_offset.comp (show Measurable (fun t : Grid.Net.Public H => t.1) from
    measurable_fst)).const_smul (mesh n).val

theorem displacement_le (H : Marks) (hn : 0 < n) (hℓ : 4 ≤ n * h)
    (t : Grid.Net.Public H) : ‖displacement H n t‖ ≤ h := by
  rw [displacement, norm_smul, Real.norm_of_nonneg (mesh n).property.le]
  refine (mul_le_of_le_one_right (mesh n).property.le (Mesh.Root.norm_offset_le _)).trans ?_
  rw [mesh_val hn, inv_le_iff_one_le_mul₀ (by positivity)]
  linarith

/-- The local readout of the exact two- and three-point motion. -/
def full (ν : Grid.Law) (W : Grid.Window) (H : Marks) (k n : ℕ) (h M : ℝ)
    (u : Test) (x : Site) : Observable :=
  let P := Grid.Net.plan W ν H k (n*h) M
  (n:ℝ)^3 • raw ν (n*h) M ((k:ℝ)^3) P.law P.data
    (fullWeights P (displacement H n) h (position (mesh n) x) u.stream)

/-- A correction to the linearized reading at a fixed cell center. -/
def residual (ν : Grid.Law) (W : Grid.Window) (H : Marks) (k n : ℕ) (h M : ℝ)
    (o : Point 2) (v : Point 2 → Point 2) : Observable :=
  let P := Grid.Net.plan W ν H k (n*h) M
  (n:ℝ)^3 • raw ν (n*h) M ((k:ℝ)^3) P.law P.data
    (residualWeights P (displacement H n) h o v)

/-- The quadratic and higher Taylor corrections on all cells. -/
def correctionArray (ν : Grid.Law) (W : Grid.Window) (H : Marks) (k : ℕ)
    (A : ℝ) (u : Test)
    (F : (Point 2 → Point 2) → Point 2 → Point 2 → Point 2) (h : ℝ)
    (n : ℕ) (x : Site) : Observable :=
  let o := position (mesh n) x
  residual ν W H k n h (depth A h) o (F (Flux.field (velocity u.stream)) o)

/-- Total two-window pairing with the exact rooted chains, including the
root intensity. The factor n³ in the reading cancels the cell volume. -/
def total {u : Test} (R : Local.Region u) (ν : Grid.Law) (z : Spacing → Spacing)
    (W : Grid.Window) (H : Marks) (k : ℕ) (A h : ℝ) (n : ℕ) : ℝ :=
  R.total ν z n h (full ν W H k n h (depth A h) u)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
