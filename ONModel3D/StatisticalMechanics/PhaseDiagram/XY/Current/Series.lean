module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Monomial
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Mul

/-! The directed current expansion as a norm-convergent series of
continuous functions. An arbitrary finite test charge specifies a sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

namespace Current

open scoped Classical

variable {I D : Type} [Fintype D]

def generating (q : D → Charge I) (A : D → ℝ) : C(I → Circle,ℂ) :=
  NormedSpace.exp (∑ i, A i • complexTest (q i))

def sector (q : D → Charge I) (A : D → ℝ) (p : Charge I) (m : D → ℕ) : ℝ :=
  if p * monomial q m = 1 then weight A m else 0

theorem sector_nonneg (q : D → Charge I) {A : D → ℝ} (ha : ∀ i, 0 ≤ A i)
    (p : Charge I) (m : D → ℕ) : 0 ≤ sector q A p m := by
  unfold sector
  split
  · exact weight_nonneg ha _
  · exact le_rfl

theorem term_eq (q : D → Charge I) (A : D → ℝ) (m : D → ℕ) :
    ∏ i, ((m i).factorial : ℝ)⁻¹ • (A i • complexTest (q i)) ^ m i =
      weight A m • complexTest (monomial q m) := by
  simp only [smul_pow,smul_smul,Finset.prod_smul,complexTest_monomial]
  apply congrArg (· • ∏ i, complexTest (q i) ^ m i)
  exact Finset.prod_congr rfl fun _ _ => by rw [div_eq_mul_inv,mul_comm]

theorem generating_series (q : D → Charge I) (A : D → ℝ) :
    HasSum (fun m : D → ℕ => weight A m • complexTest (monomial q m)) (generating q A) := by
  have h := expansion (fun i => A i • complexTest (q i))
  simp only [term_eq] at h
  exact h

variable [Fintype I]

def complexIntegral (I : Type) [Fintype I] : C(I → Circle,ℂ) →L[ℝ] ℂ := by
  let L : C(I → Circle,ℂ) →ₗ[ℝ] ℂ :=
    { toFun := fun F => ∫ x, F x ∂product I
      map_add' := fun F G => integral_add
        (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        (G.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' := fun c F => integral_smul c F }
  exact L.mkContinuous 1 fun F =>
    (norm_integral_le_of_norm_le_const (μ := product I)
      (Eventually.of_forall F.norm_coe_le_norm)).trans_eq (by simp)

def insertion (p : Charge I) : C(I → Circle,ℂ) →L[ℝ] ℝ :=
  Complex.reCLM.comp ((complexIntegral I).comp
    (ContinuousLinearMap.mul ℝ C(I → Circle,ℂ) (complexTest p)))

theorem insertion_apply (p : Charge I) (F : C(I → Circle,ℂ)) :
    insertion p F = (∫ x, complexTest p x * F x ∂product I).re := rfl

theorem insertion_term (q : D → Charge I) (A : D → ℝ) (p : Charge I) (m : D → ℕ) :
    insertion p (weight A m • complexTest (monomial q m)) = sector q A p m := by
  rw [map_smul,insertion_apply]
  simp only [← complexTest_mul,orthogonality,sector,smul_eq_mul]
  split <;> simp

theorem hasSum_sector (q : D → Charge I) (A : D → ℝ) (p : Charge I) :
    HasSum (sector q A p) (insertion p (generating q A)) := by
  have h := (insertion p).hasSum (generating_series q A)
  simp only [insertion_term] at h
  exact h

end Current

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
