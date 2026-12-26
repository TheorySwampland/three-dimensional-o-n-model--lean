module

public import ONModel3D.StatisticalMechanics.Cylinder.Vacuum.Operator
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Trace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! The embedding of continuous waves has dense image. Evaluating the
transfer at a layer amounts to pairing with a continuous kernel column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum

open MeasureTheory
open FixedCenter.Large
open scoped InnerProductSpace ComplexConjugate

variable {N L : ℕ+} {β r : ℝ}

abbrev Space (N L : ℕ+) := Lp ℂ 2 (law N L)

def lift : Wave N L →L[ℂ] Space N L := ContinuousMap.toLp 2 (law N L) ℂ

theorem lift_injective (N L : ℕ+) : Function.Injective (lift (N := N) (L := L)) := by
  have := full N L
  exact ContinuousMap.toLp_injective _

theorem lift_dense (N L : ℕ+) : DenseRange (lift (N := N) (L := L)) :=
  ContinuousMap.toLp_denseRange ℂ (law N L) ℂ (by norm_num)

theorem inner_lift (f g : Wave N L) :
    ⟪lift f, lift g⟫_ℂ = Charge.dot (law N L) f g := by
  rw [lift, ContinuousMap.inner_toLp]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

theorem norm_lift_sq (f : Wave N L) :
    ‖lift f‖^2 = ∫ s, ‖f s‖^2 ∂law N L := by
  have h := (inner_lift f f).trans (Charge.dot_self _ _)
  rw [inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact h

/-- A kernel column viewed as a vector in the layer Hilbert space. -/
def column (N L : ℕ+) (β : ℝ) : C(Layer N L, Space N L) :=
  ⟨fun s => lift (Charge.column (K N L β) s),
    lift.continuous.comp (Charge.columns (K N L β)).continuous⟩

theorem inner_column (β : ℝ) (s : Layer N L) (f : Wave N L) :
    ⟪column N L β s, lift f⟫_ℂ = B N L β f s := by
  change ⟪lift (Charge.column (K N L β) s), lift f⟫_ℂ = _
  rw [inner_lift]
  exact ((hermitian N L β).op_eq_dot f s).symm

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum
end
