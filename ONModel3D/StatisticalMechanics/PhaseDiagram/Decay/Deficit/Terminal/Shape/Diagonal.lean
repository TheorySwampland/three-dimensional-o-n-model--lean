module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Shape.Absorb
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Order
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Frame
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Low.Cauchy

/-! Diagonal restriction of a Gram block, with the squared size of the multiplier
as the exact loss in the Schatten norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Far

open Finset Matrix MeasureTheory Report Deficit.Subspace

variable {V I Ω : Type} [DecidableEq V] [Fintype V] [DecidableEq I]
    {q c : ℝ} {d : V → ℝ}

theorem diagonal_sq (hc : 0 ≤ c) (hd : ∀ i, d i ^ 2 ≤ c) :
    Schatten.top (diagonal d) ≤ Real.sqrt c := by
  refine Schatten.top_le_of_dot (Real.sqrt_nonneg _) fun x => ?_
  simp only [Real.sq_sqrt hc,dotProduct,mulVec_diagonal,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sq,mul_pow,← sq (x i)]
  exact mul_le_mul_of_nonneg_right (hd _) (sq_nonneg _)

theorem sandwich (hq : 1 < q) (hc : 0 ≤ c) (hd : ∀ i, d i ^ 2 ≤ c)
    (A : Matrix V V ℝ) :
    Schatten.norm q (diagonal d * A * diagonal d) ≤ c * Schatten.norm q A := by
  refine (Schatten.norm_mul_top_le hq _ _).trans ?_
  have he := diagonal_sq hc hd
  refine (mul_le_mul
    ((Schatten.norm_mul_le_top hq _ _).trans (mul_le_mul_of_nonneg_right he
      (Schatten.norm_nonneg _ _))) he (Schatten.top_nonneg _) (mul_nonneg
        (Real.sqrt_nonneg _) (Schatten.norm_nonneg _ _))).trans_eq ?_
  rw [mul_right_comm,← sq,Real.sq_sqrt hc]

/-- The two elementary conditions on the outer expectation. -/
structure Positive [MeasurableSpace Ω] (μ : Measure Ω) (F : (Ω → ℝ) → ℝ) : Prop where
  smul : ∀ c : ℝ, ∀ f, F (fun σ => c*f σ) = c*F f
  psd : ∀ (V : Type) [Fintype V] (Z : V → Ω → ℝ),
    (∀ i, Ladder.Walk.Tame μ (Z i)) → (gram F Z).PosSemidef

variable [MeasurableSpace Ω] {μ : Measure Ω} {F : (Ω → ℝ) → ℝ}

omit [Fintype V] [DecidableEq V] in
theorem passing_pos [IsProbabilityMeasure μ] {K l : ℕ} {P : Protocol V K}
    {q : V → Ω → ℝ} {ζ : Record K → Ω → ℝ} {ξ : Record K}
    (hq : Regular q μ) (hζ : Weight ζ) :
    Positive μ (passing P q μ l ξ ζ) := by
  refine ⟨fun c f => passing_smul c f,fun I _ Z hZ => ?_⟩
  exact Cap.frame_pos hq (fun η => (hζ.tame_test η).integrable) hζ.nonneg hZ l ξ

theorem part_gram (hF : Positive μ F) (Y Z : V → Ω → ℝ) (f : V → I) (a : I)
    (z : V → ℝ) (he : ∀ i σ, (if f i = a then Y i σ else 0) = z i * Z i σ) :
    Schatten.rowPart f a (Schatten.columnPart f a (gram F Y)) =
      diagonal z * gram F Z * diagonal z := by
  have h₀ : F (fun _ => 0) = 0 := by simpa using hF.smul 0 (fun _ => 1)
  ext i j
  rw [Schatten.rowPart_apply,Schatten.columnPart_apply,mul_diagonal,diagonal_mul]
  have h₁ : (if f i = a then if f j = a then gram F Y i j else 0 else 0) =
      F (fun σ => (if f i = a then Y i σ else 0) * (if f j = a then Y j σ else 0)) := by
    by_cases hi : f i = a <;> by_cases hj : f j = a <;> simp [gram,hi,hj,h₀]
  rw [h₁]
  simp_rw [he]
  have h₂ : (fun σ => z i * Z i σ * (z j * Z j σ)) =
      fun σ => (z i * z j) * (Z i σ * Z j σ) := by funext σ; ring
  rw [h₂,hF.smul,gram,of_apply]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Far
end
