module

public import ONModel3D.StatisticalMechanics.Cylinder.Definition.Transfer
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Operator
public import ONModel3D.StatisticalMechanics.BondTransform
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! The symmetric transfer acts on continuous layer waves by integration
against the product of uniform spin laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum

open MeasureTheory
open FixedCenter.Large
open scoped InnerProductSpace ComplexConjugate

variable {N L : ℕ+} {β r : ℝ}

abbrev law (N L : ℕ+) : Measure (Layer N L) :=
  Measure.pi fun _ : Square L => sphereLaw N

theorem full (N L : ℕ+) : (law N L).IsOpenPosMeasure :=
  Measure.pi.isOpenPosMeasure fun _ : Square L => sphereLaw N

theorem nonempty (N L : ℕ+) : Nonempty (Layer N L) :=
  nonempty_of_isProbabilityMeasure (law N L)

theorem continuous_horizontal : Continuous (horizontal (N := N) (L := L)) := by
  unfold horizontal
  fun_prop

theorem continuous_kernel (β : ℝ) :
    Continuous (fun p : Layer N L × Layer N L => kernel β p.1 p.2) := by
  have := continuous_horizontal (N := N) (L := L)
  unfold kernel
  fun_prop

theorem kernel_pos (β : ℝ) (s t : Layer N L) : 0 < kernel β s t := Real.exp_pos _

theorem kernel_symm (β : ℝ) (s t : Layer N L) : kernel β t s = kernel β s t := by
  have h (x : Square L) := real_inner_comm (s x).val (t x).val
  simp only [kernel, add_comm (horizontal t) (horizontal s), h]

def K (N L : ℕ+) (β : ℝ) : C(Layer N L × Layer N L, ℂ) :=
  ⟨fun p => (kernel β p.1 p.2 : ℂ), Complex.continuous_ofReal.comp (continuous_kernel β)⟩

theorem hermitian (N L : ℕ+) (β : ℝ) : Charge.Hermitian (K N L β) := by
  intro s t
  change (kernel β t s : ℂ) = conj (kernel β s t : ℂ)
  rw [kernel_symm β s t, Complex.conj_ofReal]

/-- Transfer on continuous waves before vacuum normalization. -/
def B (N L : ℕ+) (β : ℝ) : Wave N L →ₗ[ℂ] Wave N L :=
  (Charge.op (law N L) (K N L β)).toLinearMap

theorem B_apply (β : ℝ) (f : Wave N L) (s : Layer N L) :
    B N L β f s = ∫ t, (kernel β s t : ℂ) * f t ∂(Measure.pi fun _ : Square L => sphereLaw N) :=
  Charge.op_apply (law N L) (K N L β) f s

theorem eigen_iff {f : Wave N L} :
    IsEigenfunction β r f ↔ B N L β f = (r : ℂ) • f := by
  constructor
  · intro h
    exact ContinuousMap.ext h
  intro h s
  exact DFunLike.congr_fun h s

theorem mem_eigenspace {f : Wave N L} :
    f ∈ Module.End.eigenspace (B N L β) (r : ℂ) ↔ IsEigenfunction β r f :=
  Module.End.mem_eigenspace_iff.trans eigen_iff.symm

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum
end
