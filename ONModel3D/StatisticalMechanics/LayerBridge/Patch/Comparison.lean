module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Ratio
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Jensen
import Mathlib.Tactic.Positivity

/-! From a uniform family of angular tests to the entropy comparison
of aligned updates, os/vector/patch.md, line 56. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open MeasureTheory
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Activation (Record pr)
open Amplitude (alignedUpdate)

variable {N : ℕ+} {B D Λ : Finset Site}

def Close (i j : Fin N) (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N))
    (g : B ⊆ D) (f : B ⊆ Λ) (E : ℝ) : Prop :=
  ∀ F : Record i j → C(↥B → Circle,ℝ), Continuous F → (∀ U, UnitTest B (F U)) →
    (∫ σ, |alignedMean β D (Amplitude.length (pr i j σ)) (pull g (F (pr i j σ))) -
      alignedMean β Λ (Amplitude.length (pr i j σ)) (pull f (F (pr i j σ)))|
      ∂μ.toMeasure) ≤ E

variable {i j : Fin N} {β E E' : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}
    {g : B ⊆ D} {f : B ⊆ Λ}

theorem Close.symm (h : Close i j β μ g f E) : Close i j β μ f g E := by
  intro F hc hu
  refine Eq.trans_le (integral_congr_ae ?_) (h F hc hu)
  exact ae_of_all _ fun _ => abs_sub_comm _ _

theorem Close.mono (h : Close i j β μ g f E) (he : E ≤ E') : Close i j β μ g f E' :=
  fun F hc hu => (h F hc hu).trans he

theorem Close.testBound (h : Close i j β μ g f E) (hij : i ≠ j) (hβ : 0 < β) :
    TestBound B (alignedUpdate hij β D μ) (alignedUpdate hij β Λ μ) (12 * |β| * E) := by
  let W := witness hij β g f
  have hw : Continuous W := continuous_witness hij β g f
  let R (U : Record i j) := 12 * |β| *
    |alignedMean β D (Amplitude.length U) (pull g (W U)) -
      alignedMean β Λ (Amplitude.length U) (pull f (W U))|
  have hc {S : Finset Site} (u : B ⊆ S) :
      Continuous (fun U => alignedMean β S (Amplitude.length U) (pull u (W U))) :=
    continuous_alignedMean_param β S (Amplitude.continuous_length i j) ((continuous_pull u).comp hw)
  have hr : Continuous R := ((hc g).sub (hc f)).abs.const_mul _
  refine (testBound_of_conditional hij β μ g f hr (conditional_entropy hij hβ g f)).mono ?_
  unfold R
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h W hw (unitTest_witness hij hβ g f)) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
