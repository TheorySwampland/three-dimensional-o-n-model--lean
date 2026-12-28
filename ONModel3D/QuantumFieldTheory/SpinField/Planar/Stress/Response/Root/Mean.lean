module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Integral

/-! Combining the finitely many active cells into a single integrable
reading before averaging either magnetic probe position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Scaling


variable {ν : Grid.Law} {S : LatticeFamily} {u : Test} {k n : ℕ} {A h : ℝ}

theorem Scale.full_memLp (s : Scale n A h) (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k : ℝ)) (u : Test) (x : Site) :
    MemLp (full ν W H k n h (Mesh.depth A h) u x) 2 ν.toMeasure := by
  obtain ⟨C, hv⟩ := Flux.regular_stream u
  have hi := linear_memLp hν W H hk s.positive s.spacing s.length s.depth u x
  have hj := (s.quadratic hν W H hk hv x).1.box.memLp
  have ht := (s.remainder hν W H hk hv x).1.box.memLp
  rw [full_expansion hν W H hk s.positive s.spacing s.length s.depth s.small]
  exact (hi.add hj).add ht

def aggregate (R : Local.Region u) (ν : Grid.Law)
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (A h : ℝ) (n : ℕ) : Observable :=
  fun σ => ∑ x ∈ R.roots (mesh n), (mesh n).val ^ 3 *
    full ν W H k n h (Mesh.depth A h) u x (QFTInfra.Lattice.MaximalCorrelation.translate x σ)

theorem Scale.aggregate_memLp (s : Scale n A h) (hν : IsFreeBoundaryState betaChi ν)
    (R : Local.Region u) (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k : ℝ)) :
    MemLp (aggregate R ν W H k A h n) 2 ν.toMeasure :=
  memLp_finsetSum _ fun x _ =>
    ((s.full_memLp hν W H hk u x).comp_measurePreserving
      ((Threshold.reflected hν).1.stationary x)).const_mul _

theorem Scale.integral_aggregate (s : Scale n A h) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (R : Local.Region u) (z : Spacing → Spacing)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k : ℝ)) :
    (∫ σ, aggregate R ν W H k A h n σ *
      Smoothing.pair z (mesh n) u.left u.right u.compact_left u.compact_right h σ ∂ν.toMeasure) =
      total R ν z W H k A h n := by
  let F := Smoothing.pair z (mesh n) u.left u.right u.compact_left u.compact_right h
  have hm : MemLp F 2 ν.toMeasure :=
    (Smoothing.pair_continuous hS z _ _ _ h).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hi (x : Site) : Integrable (fun σ => full ν W H k n h (Mesh.depth A h) u x
      (QFTInfra.Lattice.MaximalCorrelation.translate x σ) * F σ) ν.toMeasure :=
    ((s.full_memLp hν W H hk u x).comp_measurePreserving
      ((Threshold.reflected hν).1.stationary x)).integrable_mul hm
  simp only [aggregate, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun x _ => (hi x).const_mul ((mesh n).val ^ 3))]
  simp only [integral_const_mul]
  rfl

def paired (R : Local.Region u) (ν : Grid.Law) (z : Spacing → Spacing)
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (A h : ℝ) (n : ℕ)
    (x y : Point 2) : ℝ :=
  ∫ σ, aggregate R ν W H k A h n σ * (Probe.signal z (mesh n) h x σ *
    Probe.signal z (mesh n) h y σ) ∂ν.toMeasure

theorem Scale.average_paired (s : Scale n A h) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (R : Local.Region u) (z : Spacing → Spacing)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k : ℝ)) :
    Probe.average u.left u.right (paired R ν z W H k A h n) =
      total R ν z W H k A h n := by
  have hi := (s.aggregate_memLp hν R W H hk).integrable (by norm_num)
  exact (Probe.average_signal z (mesh n) s.spacing u.compact_left u.compact_right hi).trans
    (s.integral_aggregate hν hS R z W H hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
