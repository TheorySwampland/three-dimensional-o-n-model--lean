module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference.Monotone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.State

/-! The mirror pairing of transverse differences of a bond. Summation by parts
moves all differences to the far copy, and the two copies are separated by
the distance of the mirror image. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference

open Critical MeasureTheory Filter StatisticalMechanics
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open Dose.Prediction (Clear)
open Detect (Row prediction)

variable {β C : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {F G : Observable}

private theorem integrable (hF : Continuous F) : Integrable F ν.toMeasure :=
  hF.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem step_parts (hν : Row β ν) (hF : Continuous F) (hG : Continuous G) (j : Fin 3) :
    ∫ σ, step j F σ * G σ ∂ν.toMeasure =
      -∫ σ, F σ * move (-Pi.single j 1) (step j G) σ ∂ν.toMeasure := by
  let e : Site := Pi.single j 1
  have hm : Continuous (move (-e) G) := move_continuous hG _
  have h₁ : ∫ σ, move e F σ * G σ ∂ν.toMeasure = ∫ σ, F σ * move (-e) G σ ∂ν.toMeasure := by
    refine Eq.trans ?_ (integral_move hν (hF.mul hm) e)
    refine integral_congr_ae (.of_forall fun σ => ?_)
    change F _ * G σ = F _ * move e (move (-e) G) σ
    rw [move_move,add_neg_cancel,move_zero]
  have h₂ : move (-e) (step j G) = G - move (-e) G := by
    change move (-e) (move e G) - move (-e) G = _
    rw [move_move,neg_add_cancel,move_zero]
  have h₃ : Integrable (fun σ => move e F σ * G σ) ν.toMeasure :=
    integrable ((move_continuous hF e).mul hG)
  have h₄ : Integrable (fun σ => F σ * G σ) ν.toMeasure := integrable (hF.mul hG)
  have h₅ : Integrable (fun σ => F σ * move (-e) G σ) ν.toMeasure := integrable (hF.mul hm)
  have he₁ (σ) : step j F σ * G σ = move e F σ * G σ - F σ * G σ := sub_mul _ _ _
  have he₂ (σ) : F σ * move (-e) (step j G) σ = F σ * G σ - F σ * move (-e) G σ := by
    rw [h₂]
    exact mul_sub _ _ _
  change _ = -∫ σ, F σ * move (-e) (step j G) σ ∂ν.toMeasure
  simp only [he₁,he₂]
  rw [integral_sub h₃ h₄,integral_sub h₄ h₅,h₁]
  ring

theorem iterate_parts (hν : Row β ν) (hF : Continuous F) (hG : Continuous G) (j : Fin 3) (n : ℕ) :
    |∫ σ, (step j)^[n] F σ * G σ ∂ν.toMeasure| =
      |∫ σ, F σ * move (n • -Pi.single j 1) ((step j)^[n] G) σ ∂ν.toMeasure| := by
  induction n generalizing F with
  | zero => simp only [Function.iterate_zero,id_eq,zero_smul,move_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih (step_continuous hF j),
      step_parts hν hF (move_continuous (iterate_continuous hG j n) _),abs_neg]
    congr 2
    funext σ
    rw [← move_step,move_move,Function.iterate_succ_apply',succ_nsmul,add_comm]

/-- All differences on one factor move to the other one. -/
theorem several_parts (hν : Row β ν) (hF : Continuous F) (hG : Continuous G) (α : Fin 3 → ℕ) :
    |∫ σ, several α F σ * G σ ∂ν.toMeasure| =
      |∫ σ, F σ * move (-fun j => (α j : ℤ)) (several α G) σ ∂ν.toMeasure| := by
  have h₁ := iterate_continuous hF 2 (α 2)
  have h₂ := iterate_continuous h₁ 1 (α 1)
  have k₁ := move_continuous (iterate_continuous hG 0 (α 0)) (α 0 • -Pi.single 0 1)
  have k₂ := move_continuous (iterate_continuous k₁ 1 (α 1)) (α 1 • -Pi.single 1 1)
  rw [several,iterate_parts hν h₂ hG,iterate_parts hν h₁ k₁,iterate_parts hν hF k₂]
  congr 2
  funext σ
  simp only [← move_iterate,move_move]
  have hs : α 2 • -Pi.single 2 1 + (α 1 • -Pi.single 1 1 + α 0 • -Pi.single 0 1) =
      (-fun j => (α j : ℤ) : Site) := by
    funext j
    fin_cases j <;> simp
  rw [hs]
  have hc (i j : Fin 3) (m n : ℕ) (Y : Observable) :
      (step i)^[m] ((step j)^[n] Y) = (step j)^[n] ((step i)^[m] Y) :=
    ((step_comm i j).iterate_iterate m n) Y
  rw [hc 2 1,hc 2 0,hc 1 0]
  rfl

theorem several_add (α γ : Fin 3 → ℕ) (X : Observable) :
    several α (several γ X) = several (α + γ) X := by
  have hc (i j : Fin 3) (m n : ℕ) (Y : Observable) :
      (step i)^[m] ((step j)^[n] Y) = (step j)^[n] ((step i)^[m] Y) :=
    ((step_comm i j).iterate_iterate m n) Y
  simp only [several,Pi.add_apply,Function.iterate_add_apply]
  rw [hc 2 0,hc 2 1,hc 1 0]

/-- The mirror image of a transverse difference. -/
theorem several_mirror (α : Fin 3 → ℕ) {i : Fin 3} (hα : α i = 0) (t : ℤ) (X : Observable)
    (σ : SpinConfiguration 2) :
    several α X (σ ∘ axisReflection i t) = several α (fun τ => X (τ ∘ axisReflection i t)) σ := by
  have hs (j : Fin 3) (hj : j ≠ i) (Y : Observable) :
      (fun τ => step j Y (τ ∘ axisReflection i t)) =
        step j (fun τ => Y (τ ∘ axisReflection i t)) := by
    funext τ
    change Y (moveSpin _ (τ ∘ _)) - Y (τ ∘ _) = Y (moveSpin _ τ ∘ _) - Y (τ ∘ _)
    congr 2
    funext x
    change τ (axisReflection i t (Pi.single j 1 + x)) = τ (Pi.single j 1 + axisReflection i t x)
    congr 1
    funext l
    by_cases hl : l = i
    · subst hl
      simp [axisReflection,Ne.symm hj]
    simp [axisReflection,hl]
  have hn (j : Fin 3) (n : ℕ) (hj : j ≠ i ∨ n = 0) (Y : Observable) :
      (fun τ => (step j)^[n] Y (τ ∘ axisReflection i t)) =
        (step j)^[n] (fun τ => Y (τ ∘ axisReflection i t)) := by
    rcases hj with hj | rfl
    · induction n generalizing Y with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih,hs j hj]
    rfl
  have hj (j : Fin 3) : j ≠ i ∨ α j = 0 := by
    by_cases h : j = i
    · exact .inr (h ▸ hα)
    exact .inl h
  have h := hn 0 (α 0) (hj 0) ((step 1)^[α 1] ((step 2)^[α 2] X))
  rw [hn 1 (α 1) (hj 1),hn 2 (α 2) (hj 2)] at h
  exact congrFun h σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference
