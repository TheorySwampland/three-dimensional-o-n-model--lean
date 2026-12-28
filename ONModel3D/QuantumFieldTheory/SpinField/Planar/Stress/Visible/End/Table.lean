module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Block

/-! Integrability and products of finite magnetic combinations, including
coincident or overlapping test families. All powers used here are
ordinary moments of the given field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

variable {ι κ : Type} {μ : FieldLaw 2}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

namespace Table

variable {A : Table ι} {B : Table κ}

theorem compact.join (ha : A.compact) (hb : B.compact) : (A.join B).compact :=
  fun _ => Block.compact_join (ha _) (hb _)

theorem off.join (ha : A.off) (hb : B.off) : (A.join B).off :=
  fun _ => Block.off_join (ha _) (hb _)

theorem map_join (T : RealTest → RealTest) (A : Table ι) (B : Table κ) :
    (A.join B).map T = (A.map T).join (B.map T) := by
  simp only [map, join, Block.map_join]

theorem map_mul (T : RealTest → RealTest) (A : Table ι) (r : ℝ) :
    (A.mul r).map T = (A.map T).mul r := rfl

variable [Fintype ι] [Fintype κ]

theorem value_mul (A : Table ι) (r : ℝ) (φ : Field 2) :
    (A.mul r).value φ = r * A.value φ := by
  simp only [mul, value, Finset.mul_sum, mul_assoc]

theorem value_join (A : Table ι) (B : Table κ) (φ : Field 2) :
    (A.join B).value φ = A.value φ * B.value φ := by
  simp only [join, value, Block.value_join, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem value_integrable (h : WardMoments μ) (A : Table ι) :
    Integrable A.value μ.toMeasure :=
  integrable_finsetSum _ fun i _ => ((A.term i).value_integrable h).const_mul _

theorem expectation (h : WardMoments μ) (A : Table ι) :
    (∫ φ, A.value φ ∂μ.toMeasure) = ∑ i, A.coeff i * mixedMoment μ (A.term i).tests := by
  rw [show A.value = (fun φ => ∑ i, A.coeff i * (A.term i).value φ) from rfl,
    integral_finsetSum _ (fun i _ => ((A.term i).value_integrable h).const_mul _)]
  simp only [integral_const_mul]
  rfl

theorem square_integrable (h : WardMoments μ) (A : Table ι) :
    Integrable (fun φ => (A.value φ)^2) μ.toMeasure := by
  have he : (A.join A).value = fun φ => (A.value φ)^2 :=
    funext fun φ => (value_join _ _ _).trans (sq _).symm
  exact he ▸ (A.join A).value_integrable h

theorem fourth_integrable (h : WardMoments μ) (A : Table ι) :
    Integrable (fun φ => (A.value φ)^4) μ.toMeasure := by
  have he : (fun φ => ((A.join A).value φ)^2) = fun φ => (A.value φ)^4 := by
    funext φ
    rw [value_join]
    ring
  exact he ▸ (A.join A).square_integrable h

def fourth (μ : FieldLaw 2) (A : Table ι) : ℝ :=
  ∫ φ, (A.value φ)^4 ∂μ.toMeasure

theorem fourth_nonneg (μ : FieldLaw 2) (A : Table ι) : 0 ≤ fourth μ A :=
  integral_nonneg fun φ => by positivity

theorem fourth_mul (μ : FieldLaw 2) (A : Table ι) (r : ℝ) :
    fourth μ (A.mul r) = r^4 * fourth μ A := by
  simp only [fourth, value_mul, mul_pow, integral_const_mul]

theorem fourth_join (μ : FieldLaw 2) (A : Table ι) :
    fourth μ A = ∫ φ, ((A.join A).join (A.join A)).value φ ∂μ.toMeasure := by
  refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
  simp only [value_join]
  ring

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
