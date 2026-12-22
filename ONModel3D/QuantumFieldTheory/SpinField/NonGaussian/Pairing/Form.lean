module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Multilinear
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Diagonal
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Moments

/-! A multilinear form for the difference between the Wick sum and
the joint moment. Its definition needs only integrability of the products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing

open Critical MeasureTheory Filter
open OrderedPhase.Wick (evaluationProduct)

variable {μ : FieldLaw 2} {n : ℕ}

/-- The integrability included in convergence of mixed moments. -/
def IntegrableWords (μ : FieldLaw 2) : Prop :=
  ∀ (k : ℕ) (g : Fin k → SpinTest 2),
    Integrable (fun ω : Field 2 => ∏ i, ω (g i)) μ.toMeasure

theorem integrableWords_of_limit {α : Type} {L : Filter α} {ρ : α → FieldLaw 2}
    (hl : HasFieldLimit L ρ μ) : IntegrableWords μ :=
  fun k g => (hl.2 k g).1

theorem IntegrableWords.pair (h : IntegrableWords μ) (u v : SpinTest 2) :
    Integrable (fun ω : Field 2 => ω u * ω v) μ.toMeasure := by
  simpa only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using h 2 ![u,v]

/-- Bilinearity holds also for signed tests in different directions. -/
def IntegrableWords.covariance (h : IntegrableWords μ) :
    SpinTest 2 →ₗ[ℝ] SpinTest 2 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => ∫ ω, ω u * ω v ∂μ.toMeasure)
    (fun u v w => by
      simp only [map_add,add_mul]
      exact integral_add (h.pair u w) (h.pair v w))
    (fun c u v => by simp only [map_smul,smul_eq_mul,mul_assoc,integral_const_mul])
    (fun u v w => by
      simp only [map_add,mul_add]
      exact integral_add (h.pair u v) (h.pair u w))
    (fun c u v => by simp only [map_smul,smul_eq_mul,mul_left_comm _ c,integral_const_mul])

def IntegrableWords.moment (h : IntegrableWords μ) (n : ℕ) :
    (Fin n → SpinTest 2) →ₘₗ[ℝ] ℝ where
  toFun := mixedMoment μ
  map_update_add' := by
    intro _ g i u v
    refine Eq.trans ?_ (integral_add (h n (Function.update g i u)) (h n (Function.update g i v)))
    exact integral_congr_ae (Eventually.of_forall fun ω =>
      (evaluationProduct n ω).map_update_add g i u v)
  map_update_smul' := by
    intro _ g i c u
    refine Eq.trans ?_ (integral_smul c (fun ω : Field 2 => ∏ j, ω (Function.update g i u j)))
    exact integral_congr_ae (Eventually.of_forall fun ω =>
      (evaluationProduct n ω).map_update_smul g i c u)

/-- Unnormalized Wick deficit. No variance is divided out. -/
def IntegrableWords.gap (h : IntegrableWords μ) (n : ℕ) : (Fin n → SpinTest 2) →ₘₗ[ℝ] ℝ :=
  pairingForm h.covariance n - h.moment n

theorem IntegrableWords.gap_apply (h : IntegrableWords μ) (g : Fin n → SpinTest 2) :
    h.gap n g = wickMoment μ g - mixedMoment μ g := rfl

theorem IntegrableWords.gap_nonneg (h : IntegrableWords μ) (hb : WordBound μ)
    (l : Fin n → Fin 2) {f : Fin n → RealTest} (hf : ∀ i x, 0 ≤ f i x) :
    0 ≤ h.gap n (fun i => componentTest (l i) (f i)) :=
  sub_nonneg.mpr (hb.wick l hf).2

/-- Rotation to any unit direction preserves the full diagonal deficit. -/
theorem IntegrableWords.gap_diagonal (h : IntegrableWords μ) (hb : WordBound μ)
    {e : SpinSpace 2} (he : ‖e‖ = 1) (f : RealTest) (n : ℕ) :
    h.gap n (fun _ => directionalTest e f) =
      diagonal (∫ ω, (ω (componentTest 0 f))^2 ∂μ.toMeasure) n -
        ∫ ω, (ω (componentTest 0 f))^n ∂μ.toMeasure := by
  have h2 := hb.projection he (fun _ : Fin 2 => f)
  simp only [mixedMoment,Fin.prod_const,sq] at h2
  rw [h.gap_apply,hb.projection he (fun _ : Fin n => f),wickMoment,pairSum_const]
  simp only [Finset.card_univ,Fintype.card_fin,mixedMoment,Fin.prod_const,h2,sq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing
end
