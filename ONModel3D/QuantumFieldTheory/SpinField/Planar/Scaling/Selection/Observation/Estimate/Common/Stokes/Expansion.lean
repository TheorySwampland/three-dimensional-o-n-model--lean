module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Plan

/-! A root of the ordinary Gaussian report mesh under a matrix
potential. Its affine part contracts against exactly the physical
stress tensor of the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical NonGaussian Stress Stress.Fixed Stress.Fixed.Construction
open Mesh Response MeasureTheory QFTInfra.Foundation
open Response.Root (Weight Joint weights raw displacement measurable_displacement
  displacement_le residual Scale)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable {ν : Grid.Law} {k n : ℕ} {h d C : ℝ} {A : Potential}

def full (ν : Grid.Law) (W : Grid.Window) (H : Grid.Marks) (k n : ℕ) (h M : ℝ)
    (A : Potential) (x : Site) : Observable :=
  let P := Grid.Net.plan W ν H k (n*h) M
  (n:ℝ)^3 • raw ν (n*h) M ((k:ℝ)^3) P.law P.data
    (fullWeights P (displacement H n) h (position (mesh n) x) A)

def linearArray (ν : Grid.Law) (W : Grid.Window) (H : Grid.Marks) (k : ℕ)
    (d : ℝ) (A : Potential) (h : ℝ) (n : ℕ) (x : Site) : Observable :=
  fun σ => contraction (Stress.strain (velocity A) (position (mesh n) x))
    (Mesh.physical (Grid.Net.reading W ν H k) (fun _ => h) d n σ)

def correctionArray (ν : Grid.Law) (W : Grid.Window) (H : Grid.Marks) (k : ℕ)
    (d : ℝ) (A : Potential)
    (F : (Point 2 → Point 2) → Point 2 → Point 2 → Point 2) (h : ℝ)
    (n : ℕ) (x : Site) : Observable :=
  let o := position (mesh n) x
  residual ν W H k n h (depth d h) o (F (Flux.field (velocity A)) o)

theorem full_expansion (s : Scale n d h) (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k:ℝ))
    (hv : Flux.Regular (Flux.field (velocity A)) C) (x : Site) :
    full ν W H k n h (depth d h) A x =
      linearArray ν W H k d A h n x +
      correctionArray ν W H k d A Flux.quadratic h n x +
      correctionArray ν W H k d A Flux.remainder h n x := by
  let o := position (mesh n) x
  have hp := Grid.Net.valid_plan W H hν hk s.length s.depth
  have hB : 1 ≤ max 2 (Grid.Net.variancePrice W k) :=
    (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)
  have he := (plan hp (Signal.rate_pos _) hB s.depth s.spacing
    (measurable_displacement H n) (displacement_le H s.positive s.length) s.small hv o).2
      (n*h) ((k:ℝ)^3)
  dsimp only at he
  unfold full
  dsimp only
  rw [he,smul_add,smul_add]
  congr 2
  funext σ
  rw [linearArray, Mesh.physical, contraction_smul_right]
  exact congrArg ((n:ℝ)^3 * ·)
    (Response.Root.contraction_net hν W H hk s.length s.depth
      (strain_symm _ o) (velocity_trace A o) σ).symm

theorem condition (s : Scale n d h) (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k:ℝ))
    (hv : Flux.Regular (Flux.field (velocity A)) C) (a : Site)
    {X : Observable} (hX : Continuous X) :
    let M := Mesh.depth d h
    let G := localPair ν W H k n h M A a X
    Integrable G (Grid.Net.law H).toMeasure ∧
      (mesh n).val ^ 3 * (∫ σ, full ν W H k n h M A a (moveSpin a σ) * X σ ∂ν.toMeasure) =
      (k:ℝ)^3 * (n*h)⁻¹ ^ 3 * ∫ t, G t ∂(Grid.Net.law H).toMeasure := by
  let o := position (mesh n) a
  have hp := Grid.Net.valid_plan W H hν hk s.length s.depth
  have hB : 1 ≤ max 2 (Grid.Net.variancePrice W k) :=
    (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)
  have hj := (plan hp (Signal.rate_pos _) hB s.depth s.spacing (measurable_displacement H n)
    (displacement_le H s.positive s.length) s.small hv o).1
  obtain ⟨hi,he⟩ := hj.condition hν a hX
  refine ⟨hi,?_⟩
  refine Eq.trans ?_ (congrArg ((k:ℝ)^3 * (n*h)⁻¹ ^ 3 * ·) he.symm)
  simp only [full,Pi.smul_apply,smul_eq_mul,raw,mul_assoc,integral_const_mul,o]
  have hn := s.positive
  rw [mesh_val hn]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
end
