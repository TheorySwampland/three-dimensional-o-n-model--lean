module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Erase

/-! From noisy marked reports to an ordinary spin integral. Every
term under the remaining expectation is a local posterior reading
or one of the original spin windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report

open Critical NonGaussian MeasureTheory ProbabilityTheory
open Stress.Fixed Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (MeanAbs)
open Mesh.Chain.Detector (joint)
open Response.Probe (Sample Bounds)

open Selection.Observation.Estimate.Ward.Detector (position position_eq picked)
open Mesh.Chain (Jet Potential)
open Response.Probe (FiniteMoment)

variable {I : Type} [Fintype I] {ν : Grid.Law} {T : Grid.Table I} {h a B M E : ℝ}
    {V : Jet} {H : Potential} {n : ℕ}

omit [Fintype I] in
theorem finite (ht : Bounds ν h a B T) (hh : 0 < h) (ha : 0 < a) (hB : 1 ≤ B) :
    FiniteMoment ν T := by
  refine ⟨fun j => (ht.signal j).window ha hB, ?_⟩
  intro i d j
  have hm : Chain.cost h d ≠ 0 := by unfold Chain.cost; split <;> positivity
  have he := (Posterior.Window.const ν (Chain.cost h d)⁻¹).mul ((ht.velocity i d j).window ha hB)
  simpa only [Response.Probe.normal, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hm]
    using he

def average (ν : Grid.Law) (D : Plan T V H M) : Observable :=
  fun σ => ∫ ξ, kept ν D (σ, ξ) ∂Grid.noise I

theorem integrated (D : Plan T V H M) (ht : Bounds ν h a B T)
    (hh : 0 < h) (ha : 0 < a) (hB : 1 ≤ B) (hH : ∀ x y, H y x = -H x y)
    (e : Fin n ↪ I × Fin 2) (hd : ∀ i, (D i).Clear e) (c : ℝ)
    (j : (Fin 2 → I) → Fin 2) (k : (Fin 3 → I) → Fin 3)
    (hr : MeanAbs (joint ν I).toMeasure (fun p => motionError ν T V H p * mark T e c p) E) :
    Integrable (fun σ => average ν D σ * (magnetic T e σ - c)) ν.toMeasure ∧
      |(∑ t, ∫ σ, picked T V e t σ ∂ν.toMeasure) -
        ∫ σ, average ν D σ * (magnetic T e σ - c) ∂ν.toMeasure| ≤
        localCost ν D h a B c n + farPrice ν T V H h a B c M n j k + E := by
  have hp := position_bound D ht hh ha hB hH e c j k hr
  obtain ⟨hi, he⟩ := position_eq (finite ht hh ha hB) V e c
  have hm : Integrable (fun p => kept ν D p * mark T e c p) (joint ν I).toMeasure :=
    (hi.sub hp.integrable).congr (.of_forall fun _ => sub_sub_cancel _ _)
  obtain ⟨hx, hx'⟩ := erase e hm (kept_flip e D hd)
  change Integrable _ (ν.toMeasure.prod (Grid.noise I)) at hx
  have hm' : (∫ p, kept ν D p * mark T e c p ∂(joint ν I).toMeasure) =
      ∫ σ, average ν D σ * (magnetic T e σ - c) ∂ν.toMeasure := by
    rw [hx', show (joint ν I).toMeasure = ν.toMeasure.prod (Grid.noise I) from rfl,
      integral_prod _ hx]
    simp only [average, integral_mul_const]
  constructor
  · simpa only [average, integral_mul_const] using hx.integral_prod_left
  · rw [← hm', ← he, ← integral_sub hi hm]
    exact hp.estimate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report
end
