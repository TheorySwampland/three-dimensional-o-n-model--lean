module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Panel.Read
import Mathlib.Tactic.Ring

/-! Subtract the two center choices on the same panel. No
independence of the marked probe and the wall is required.
The difference controls the ordinary mean of the retained sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Posterior Mesh
open Mesh.Height
open Chain.Detector (joint)
open Response.Probe (Sample Bounds normal)
open Equator.Trace.Source.Local.Report (mark mark_square markCost noise_eq noiseCost)
open Selection.Observation.Estimate.Ward
open scoped Classical

variable {I : Type} [Fintype I] {ν : Grid.Law} {r : ℕ} {X : Observable}
    {T : Grid.Table I} {A : Finset Site} {L h a B : ℝ}
    {V : I → Chain.Label → Fin 2 → Observable} {n : ℕ}

open QFTInfra.Foundation
open Detector (picked position factor)
open Equator.Trace.Source.Local
open Chain (MeanAbs)
open Selection.Observation.Estimate.Discrete.Common
open Selection.Observation.Estimate.Discrete.Change

variable {U : Set (Point 2)} {K M D E w R : ℝ} {s : Spacing} {Z : Stokes.Potential}

open Report (Plan)
variable {J : Chain.Jet} {H : Chain.Potential} {e : Fin n ↪ I × Fin 2}
  {P : Plan T J H w} {c B₀ B₁ : ℝ}

def Tested (ν : Grid.Law) (r : ℕ) {T : Grid.Table I} {J : Chain.Jet} {H : Chain.Potential}
    {w : ℝ} (P : Plan T J H w) (e : Fin n ↪ I × Fin 2) (c B : ℝ) : Prop :=
  ∀ X, WallTest r X →
    Integrable (fun σ => Report.average ν P σ * (X σ * (Report.magnetic T e σ - c))) ν.toMeasure ∧
    |(∑ k, ∫ σ, picked T J e k σ * X σ ∂ν.toMeasure) -
      ∫ σ, Report.average ν P σ * (X σ * (Report.magnetic T e σ - c)) ∂ν.toMeasure| ≤ B

theorem Tested.mean (h₀ : Tested ν r P e 0 B₀) (h₁ : Tested ν r P e 1 B₁) :
    Integrable (Report.average ν P) ν.toMeasure ∧
    |∫ σ, Report.average ν P σ ∂ν.toMeasure| ≤ B₀+B₁ := by
  have ht : WallTest r (fun _ => 1) :=
    ⟨measurable_const,fun _ _ _ => rfl,fun _ => le_of_eq abs_one⟩
  obtain ⟨hi,he⟩ := h₀ _ ht
  obtain ⟨hj,hf⟩ := h₁ _ ht
  let F := Report.average ν P
  let G := Report.magnetic T e
  have hu : F = fun σ => F σ * (1 * (G σ - 0)) - F σ * (1 * (G σ - 1)) := by
    funext σ
    ring
  change Integrable F _ ∧ |∫ σ, F σ ∂ν.toMeasure| ≤ _
  rw [hu]
  refine ⟨hi.sub hj,?_⟩
  rw [integral_sub hi hj]
  exact (abs_sub_le _ _ _).trans (add_le_add ((abs_sub_comm ..).le.trans he) hf)

theorem Tested.centered (h₀ : Tested ν r P e 0 B₀) (h₁ : Tested ν r P e 1 B₁)
    (hx : WallTest r X)
    (hm : |∫ σ, X σ * Report.magnetic T e σ ∂ν.toMeasure| ≤ K) :
    |(∑ k, ∫ σ, picked T J e k σ * X σ ∂ν.toMeasure) -
      ∫ σ, Report.average ν P σ * (X σ * Report.magnetic T e σ -
        ∫ τ, X τ * Report.magnetic T e τ ∂ν.toMeasure) ∂ν.toMeasure| ≤ B₀+(B₀+B₁)*K := by
  obtain ⟨hi,he⟩ := h₀ _ hx
  obtain ⟨hj,hf⟩ := h₀.mean h₁
  simp only [sub_zero] at hi he
  simp only [mul_sub]
  rw [integral_sub hi (hj.mul_const _),integral_mul_const,sub_sub_eq_add_sub,
    add_sub_right_comm]
  refine (abs_add_le _ _).trans (add_le_add he ?_)
  rw [abs_mul]
  exact mul_le_mul hf hm (abs_nonneg _) ((abs_nonneg _).trans hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
