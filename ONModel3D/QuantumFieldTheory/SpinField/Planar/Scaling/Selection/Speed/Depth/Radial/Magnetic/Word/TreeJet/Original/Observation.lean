module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Translate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Evaluate a private observation on a fixed spin configuration by
integrating out the shared layer of independent letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Finset WordJet PowerSeries
open scoped Classical

open Critical MeasureTheory NonGaussian Stress.Fixed
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Chain.Scale.Report.Gain.Carrier (reader)
open Meet.Mixing.Private (observe array)
open UniqueCFT.Report (Reads Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {L m : ℕ}
    {S : Finset Site} {D E : Set Site} {ν : ProbabilityMeasure Ω}
    (Y : Kernel (↥S → A) I) (P : Sensor A 0 L)

namespace Kernel

def obs (i : I) : Observable := observe (reader P) S (fun y => Y.prob y i)

def value (f : I → ℝ) : Observable := fun σ => ∑ i, Y.obs P i σ * f i

theorem obs_nonneg (i : I) (σ : Ω) : 0 ≤ Y.obs P i σ :=
  sum_nonneg fun _ _ => mul_nonneg (Law.positive _ _).le (Y.nonneg ..)

theorem obs_total (σ : Ω) : ∑ i, Y.obs P i σ = 1 := by
  simp only [obs,Meet.Mixing.Private.observe,Law.mean]
  rw [sum_comm]
  simp only [← mul_sum,Y.total,mul_one,Law.total]

theorem obs_le (i : I) (σ : Ω) : Y.obs P i σ ≤ 1 :=
  (single_le_sum (f := fun i => Y.obs P i σ) (fun i _ => Y.obs_nonneg P i σ)
    (mem_univ i)).trans_eq (Y.obs_total P σ)

theorem obs_measurable (i : I) : Measurable (Y.obs P i) :=
  Finset.measurable_sum _ fun y _ =>
    (Meet.Mixing.Private.measurable (reader P) S y).mul measurable_const

theorem obs_test (i : I) : Test (Y.obs P i) 1 :=
  ⟨Y.obs_measurable P i,fun σ => (abs_of_nonneg (Y.obs_nonneg P i σ)).trans_le
    (Y.obs_le P i σ)⟩

theorem value_measurable (f : I → ℝ) : Measurable (Y.value P f) :=
  Finset.measurable_sum _ fun i _ => (Y.obs_measurable P i).mul measurable_const

theorem value_le {f : I → ℝ} {C : ℝ} (hf : ∀ i, |f i| ≤ C) (σ : Ω) :
    |Y.value P f σ| ≤ C := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, Y.obs P i σ * C := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul,abs_of_nonneg (Y.obs_nonneg P i σ)]
      exact mul_le_mul_of_nonneg_left (hf i) (Y.obs_nonneg P i σ)
    _ = _ := by rw [← sum_mul,Y.obs_total,one_mul]

theorem value_test {f : I → ℝ} {C : ℝ} (hf : ∀ i, |f i| ≤ C) : Test (Y.value P f) C :=
  ⟨Y.value_measurable P f,Y.value_le P hf⟩

theorem value_eq (f : I → ℝ) :
    Y.value P f = observe (reader P) S (fun y => ∑ i, Y.prob y i * f i) := by
  funext σ
  simp only [value,obs,Meet.Mixing.Private.observe,Law.mean,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum]

end Kernel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
