module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Trim

/-!
# Coarse coordinates and their covariance projection
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian

open MeasureTheory ProbabilityTheory Gap.Report

variable {I : Type} [Fintype I] {a b c t u : ℝ}

open Matrix

variable {J : Type} [Fintype J] {f : Table I → ℝ} {M : ℝ}

/-- The columns may include zeros, for instance for empty cells of a
fixed partition. The covariance of the retained part is a projection. -/
structure Frame (I J : Type) [Fintype I] [Fintype J] where
  map : Matrix I J ℝ
  square : (map * mapᵀ) * (map * mapᵀ) = map * mapᵀ

namespace Frame

variable (A : Frame I J)

def proj : Matrix I I ℝ := A.map * A.mapᵀ

theorem symmetric : A.projᵀ = A.proj := by
  rw [proj,transpose_mul,transpose_transpose]

theorem proj_sq : A.proj * A.proj = A.proj := A.square

variable [DecidableEq I]

def rest : Matrix I I ℝ := 1 - A.proj

theorem law_map : A.map * A.mapᵀ + A.rest * A.restᵀ = 1 := by
  change A.proj + (1-A.proj)*(1-A.proj)ᵀ = 1
  rw [transpose_sub,transpose_one,A.symmetric,sub_mul,one_mul,mul_sub,mul_one,A.proj_sq,
    sub_self, sub_zero,add_comm,sub_add_cancel]

theorem law_proj : A.proj * A.projᵀ + A.rest * A.restᵀ = 1 := by
  rw [A.symmetric,A.proj_sq]
  exact A.law_map

def filtered (f : Table I → ℝ) : Table J → ℝ := trim A.map A.rest f

def lifted (f : Table I → ℝ) : Table I → ℝ := trim A.proj A.rest f

theorem filtered_test (hf : Test f M) : Test (A.filtered f) M :=
  trim_test A.map A.rest hf

theorem lifted_test (hf : Test f M) : Test (A.lifted f) M :=
  trim_test A.proj A.rest hf

theorem filtered_value (hf : Test f M) (v : Table J) :
    smooth (A.filtered f) v = smooth f (A.map *ᵥ v) :=
  smooth_trim A.law_map hf v

theorem lifted_value (hf : Test f M) (v : Table I) :
    smooth (A.lifted f) v = smooth f (A.proj *ᵥ v) :=
  smooth_trim A.law_proj hf v

theorem lifted_contract (hf : Test f M) :
    Flow.energy (law I) (A.lifted f) ≤ Flow.energy (law I) f :=
  trim_contract A.law_proj hf

theorem readout (hf : Test f M) (v : Table I) :
    smooth (A.filtered f) (A.mapᵀ *ᵥ v) = smooth f (A.proj *ᵥ v) := by
  rw [A.filtered_value hf,mulVec_mulVec]
  rfl

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian
end
