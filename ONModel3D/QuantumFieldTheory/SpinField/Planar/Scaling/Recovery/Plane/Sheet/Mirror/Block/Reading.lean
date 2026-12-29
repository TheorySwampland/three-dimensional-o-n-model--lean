module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Block.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Bound

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Block

open Filter MeasureTheory Set
open StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Stiffness.Markov (level lower upper mirror reindex)
open Scaling.Equator.Plane (Bit)
open Scaling.Equator.Plane.Bridge
open Scaling.Equator.Loop.Time
open scoped ComplexConjugate ComplexInnerProductSpace

open Time (Bounded readLp readLp_ae project bounded_memLp)
open Light.Plane (Whole)

variable {ν : ProbabilityMeasure Config} {s t : Finset Bit}

/-- Bounded readings on the closed upper half of the spin lattice. -/
def readings : Submodule ℂ (Config → ℂ) where
  carrier := {F | Measurable[observed 2 (upper 0 0)] F ∧ Bounded F}
  zero_mem' := ⟨measurable_const,0,fun _ => norm_zero.le⟩
  add_mem' := by
    rintro F G ⟨hf,C,hC⟩ ⟨hg,D,hD⟩
    exact ⟨hf.add hg,C+D,fun σ => (norm_add_le _ _).trans (add_le_add (hC σ) (hD σ))⟩
  smul_mem' := by
    rintro c F ⟨hf,C,hC⟩
    exact ⟨measurable_const.mul hf,‖c‖*C,fun σ =>
      (norm_mul c (F σ)).trans_le (mul_le_mul_of_nonneg_left (hC σ) (norm_nonneg _))⟩

abbrev Reading := ↥readings

theorem measurable_read (V : Reading) : Measurable[observed 2 (upper 0 0)] V.val := V.prop.1

theorem bound_read (V : Reading) : Bounded V.val := V.prop.2

theorem read_memLp (ν : ProbabilityMeasure Config) (V : Reading) : MemLp V.val 2 ν.toMeasure :=
  bounded_memLp ν ((measurable_read V).mono (observed_le 2 _) le_rfl) (bound_read V)

def vector (ν : ProbabilityMeasure Config) : Reading →ₗ[ℂ] Lp ℂ 2 ν.toMeasure where
  toFun V := (read_memLp ν V).toLp _
  map_add' V W := by
    apply Lp.ext
    exact (read_memLp ν (V+W)).coeFn_toLp.trans
      ((Lp.coeFn_add _ _).trans ((read_memLp ν V).coeFn_toLp.add
        (read_memLp ν W).coeFn_toLp)).symm
  map_smul' c V := by
    apply Lp.ext
    exact (read_memLp ν (c • V)).coeFn_toLp.trans
      ((Lp.coeFn_smul _ _).trans ((read_memLp ν V).coeFn_toLp.const_smul c)).symm

theorem vector_ae (ν : ProbabilityMeasure Config) (V : Reading) :
    ⇑(vector ν V) =ᵐ[ν.toMeasure] V.val := (read_memLp ν V).coeFn_toLp

def compress (ν : ProbabilityMeasure Config) : Reading →ₗ[ℂ] Whole ν :=
  (lpMeas ℂ ℂ face 2 ν.toMeasure).orthogonalProjectionOnto.toLinearMap.comp (vector ν)

theorem compress_ae (ν : ProbabilityMeasure Config) (V : Reading) :
    ⇑(compress ν V).val =ᵐ[ν.toMeasure] mean ν 0 0 V.val :=
  (read_memLp ν V).condExpL2_ae_eq_condExp (𝕜 := ℂ) face_le

theorem compress_norm (hν : IsFreeBoundaryState betaChi ν) (V : Reading) :
    (‖compress ν V‖^2 : ℝ) =
      (∫ σ, V.val σ * conj (V.val (reflection 0 0 σ)) ∂ν.toMeasure).re := by
  rw [reflected_square hν (b := false) (j := 0) (m := 0) (read_memLp ν V) (measurable_read V),
    Complex.ofReal_re]
  change ‖(compress ν V).val‖^2 = _
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),L2.inner_def,← integral_re]
  · refine integral_congr_ae ?_
    filter_upwards [compress_ae ν V] with σ hσ
    rw [hσ,inner_self_eq_norm_sq]
  · exact L2.integrable_inner _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Block
end
