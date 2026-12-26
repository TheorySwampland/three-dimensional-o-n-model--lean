module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Regenerate

/-! A family of bounded local readings and the simultaneous translation of a subfamily.
These are the local terms in the separation hypothesis of the merging theorem. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge

open Finset
open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Cumulant (ball)
open Cumulant.Model (sites IsFace ht_ball)

variable {ι : Type} [DecidableEq ι] {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {x : ι → Site} {X : ι → SpinConfiguration N → ℝ} {B : ι → ℝ}
  {D U : Finset ι} {i : ι} {r g v K : ℕ} {n : Normal}

/-- The readings on a block `D`, each supported in the same radius around its position. -/
structure Reads (D : Finset ι) (x : ι → Site) (r : ℕ)
    (X : ι → SpinConfiguration N → ℝ) (B : ι → ℝ) : Prop where
  field : ∀ i ∈ D, Measurable[sites (ball (x i) r)] (X i)
  bound : ∀ i ∈ D, ∀ σ, |X i σ| ≤ B i

/-- Translate precisely the labels of `U`. -/
def relocate (U : Finset ι) (z : Site) (x : ι → Site) : ι → Site :=
  fun i => if i ∈ U then x i + z else x i

def translate (U : Finset ι) (z : Site) (X : ι → SpinConfiguration N → ℝ) :
    ι → SpinConfiguration N → ℝ :=
  fun i σ => if i ∈ U then X i (Cumulant.Model.move z σ) else X i σ

/-- The uncorrected moment on `D`. -/
def moment (ν : ProbabilityMeasure (SpinConfiguration N)) (D : Finset ι)
    (X : ι → SpinConfiguration N → ℝ) : ℝ := ∫ σ, ∏ i ∈ D, X i σ ∂ν.toMeasure

omit [DecidableEq ι] in
theorem Reads.nonneg (h : Reads D x r X B) (i : ι) (hi : i ∈ D) : 0 ≤ B i := by
  obtain ⟨σ⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  exact (abs_nonneg _).trans (h.bound i hi fun _ => σ)

omit [DecidableEq ι] in
theorem Reads.prod_nonneg (h : Reads D x r X B) : 0 ≤ ∏ i ∈ D, B i :=
  Finset.prod_nonneg h.nonneg

omit [DecidableEq ι] in
theorem Reads.measurable (h : Reads D x r X B) (hu : U ⊆ D) :
    Measurable fun σ => ∏ i ∈ U, X i σ :=
  Finset.measurable_fun_prod _ fun _ hi => (h.field _ (hu hi)).mono (Cumulant.Model.sites_le _) le_rfl

omit [DecidableEq ι] in
theorem Reads.depends (h : Reads D x r X B) (hu : U ⊆ D) {P : Set Site}
    (hp : ∀ i ∈ U, ball (x i) r ⊆ P) :
    DependsOn (fun σ => ∏ i ∈ U, X i σ) P := fun _ _ he =>
  prod_congr rfl fun i hi => Cumulant.Model.dependsOn_of_measurable (h.field _ (hu hi))
    fun y hy => he y (hp i hi hy)

omit [DecidableEq ι] in
theorem Reads.abs_le (h : Reads D x r X B) (hu : U ⊆ D) (σ : SpinConfiguration N) :
    |∏ i ∈ U, X i σ| ≤ ∏ i ∈ U, B i := by
  rw [abs_prod]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => h.bound _ (hu hi) σ

theorem Reads.translate (h : Reads D x r X B) (U : Finset ι) (z : Site) :
    Reads D (relocate U z x) r (translate U z X) B := by
  constructor
  · intro i hi
    unfold Merge.translate
    by_cases hu : i ∈ U
    · rw [show relocate U z x i = x i + z from ite_eq_left hu]
      simp only [ite_eq_left hu]
      refine (Cumulant.Model.sites_move z (h.field i hi)).mono (Cumulant.Model.sites_mono ?_) le_rfl
      intro y hy c
      have h₁ := hy c
      rw [Pi.sub_apply] at h₁
      rw [Pi.add_apply, ← sub_sub, sub_right_comm]
      exact h₁
    · rw [show relocate U z x i = x i from ite_eq_right hu]
      simpa only [ite_eq_right hu] using h.field i hi
  · intro i hi σ
    unfold Merge.translate
    split <;> exact h.bound i hi _

theorem translate_zero (U : Finset ι) (X : ι → SpinConfiguration N → ℝ) : translate U 0 X = X := by
  funext i σ
  simp [translate, move_zero]

theorem translate_prod (hu : U ⊆ D) (z : Site) (X : ι → SpinConfiguration N → ℝ)
    (σ : SpinConfiguration N) :
    ∏ i ∈ D, translate U z X i σ =
      (∏ i ∈ U, X i (Cumulant.Model.move z σ)) * ∏ i ∈ D \ U, X i σ := by
  rw [← prod_sdiff hu, mul_comm]
  exact congrArg₂ (· * ·) (prod_congr rfl fun i hi => ite_eq_left hi)
    (prod_congr rfl fun i hi => ite_eq_right (mem_sdiff.1 hi).2)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge
end
