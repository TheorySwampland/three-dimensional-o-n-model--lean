module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Decision
import Mathlib.Probability.ConditionalProbability

/-! A measurable event of any family of real magnetic readings can be
classified in mean by a finite continuous decision. Both null events
and events of full mass are included. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Decision

open MeasureTheory Set
open ProbabilityTheory (cond_isProbabilityMeasure cond_apply)
open scoped ENNReal

variable {I J : Type*}

def pull (F : Decision I) (g : I → J) : Decision J where
  count := F.count
  label := g ∘ F.label
  score := F.score
  range := F.range

theorem read_pull (F : Decision I) (g : I → J) (r : J → ℝ) :
    (F.pull g).read r = F.read (r ∘ g) := rfl

def one (I : Type*) : Decision I :=
  ⟨0,Fin.elim0,1,fun _ => ⟨zero_le_one,le_rfl⟩⟩

theorem read_one (x : I → ℝ) : (one I).read x = 1 := rfl

variable {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ] {s : Set (I → ℝ)} {ε : ℝ}

private theorem local_le (h : μ s ≠ 0) {f : (I → ℝ) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∫ x in s, f x ∂μ) ≤ ∫ x, f x ∂ProbabilityTheory.cond μ s := by
  have he : 0 < μ.real s :=
    lt_of_le_of_ne measureReal_nonneg (Ne.symm ((measureReal_ne_zero_iff (measure_ne_top _ _)).mpr h))
  have hu : μ.real s ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  rw [ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  exact le_mul_of_one_le_left (integral_nonneg hf) ((one_le_inv₀ he).mpr hu)

theorem event (hs : MeasurableSet s) (he : 0 < ε) :
    ∃ F : Decision I, F.cost (μ.restrict sᶜ) (μ.restrict s) < ε := by
  by_cases hx : μ s = 0
  · let F : Decision I := ⟨0,Fin.elim0,0,fun _ => ⟨le_rfl,zero_le_one⟩⟩
    refine ⟨F,?_⟩
    have hF (x) : F.read x = 0 := rfl
    simpa only [cost,hF,Measure.restrict_eq_zero.mpr hx,integral_zero,integral_zero_measure,
      zero_add] using he
  by_cases hy : μ sᶜ = 0
  · refine ⟨one I,?_⟩
    simpa only [cost,read_one,Measure.restrict_eq_zero.mpr hy,integral_zero_measure,
      sub_self,integral_zero,zero_add] using he
  have := cond_isProbabilityMeasure hx
  have := cond_isProbabilityMeasure hy
  have hm : (ProbabilityTheory.cond μ sᶜ).MutuallySingular (ProbabilityTheory.cond μ s) := by
    refine ⟨s,hs,?_,?_⟩
    · simp [cond_apply hs.compl μ s]
    · simp [cond_apply hs μ sᶜ]
  obtain ⟨F,hF⟩ := singular_iff.mp hm _ he
  exact ⟨F,(add_le_add (local_le hy (fun x => (F.bound x).1))
    (local_le hx (fun x => sub_nonneg.mpr (F.bound x).2))).trans_lt hF⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Decision
end
