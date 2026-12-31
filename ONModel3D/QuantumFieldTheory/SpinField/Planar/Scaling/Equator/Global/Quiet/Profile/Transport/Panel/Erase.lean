module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Panel.Position

/-! The exterior test depends only on the spin configuration.
Flipping each marked noise therefore leaves it unchanged. -/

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

open Report (Plan kept average magnetic)

theorem erase {J : Chain.Jet} {H : Chain.Potential}
    (ht : Response.Probe.FiniteMoment ν T)
    (P : Plan T J H w) (e : Fin n ↪ I × Fin 2) (hd : ∀ i, (P i).Clear e)
    (c : ℝ) (hx : WallTest r X)
    (hp : MeanAbs (joint ν I).toMeasure
      (fun p => position T J ν e c p - kept ν P p * mark T e c p) E) :
    Integrable (fun σ => Report.average ν P σ * (X σ * (Report.magnetic T e σ - c))) ν.toMeasure ∧
    |(∫ p, position T J ν e c p * X p.1 ∂(joint ν I).toMeasure) -
      ∫ σ, Report.average ν P σ * (X σ * (Report.magnetic T e σ - c)) ∂ν.toMeasure| ≤ E := by
  let μ := (joint ν I).toMeasure
  have hi := (Detector.position_eq ht J e c).1
  have hX {Z : Sample I → ℝ} (hZ : Integrable Z μ) :
      Integrable (fun p => Z p * X p.1) μ :=
    hZ.mul_bdd (hx.measurable.comp measurable_fst).aestronglyMeasurable (c := 1)
      (.of_forall fun p => by rw [Real.norm_eq_abs]; exact hx.unit p.1)
  have hm : Integrable (fun p => kept ν P p * mark T e c p) μ :=
    (hi.sub hp.integrable).congr (.of_forall fun _ => sub_sub_cancel _ _)
  have hh : Integrable (fun p => (kept ν P p * X p.1) * mark T e c p) μ :=
    (hX hm).congr (.of_forall fun _ => mul_right_comm ..)
  obtain ⟨hy,he⟩ := Report.erase e hh (fun k p => by
    rw [Report.kept_flip e P hd k,Response.Probe.flip_fst])
  change Integrable _ (ν.toMeasure.prod (Grid.noise I)) at hy
  have h₀ : (∫ p, kept ν P p * mark T e c p * X p.1 ∂μ) =
      ∫ σ, Report.average ν P σ * (X σ * (Report.magnetic T e σ - c)) ∂ν.toMeasure := by
    refine (integral_congr_ae (.of_forall fun p => mul_right_comm _ _ _)).trans (he.trans ?_)
    rw [show (joint ν I).toMeasure = ν.toMeasure.prod (Grid.noise I) from rfl,
      integral_prod _ hy]
    simp only [Report.average,integral_mul_const,mul_assoc]
  constructor
  · simpa only [Report.average,integral_mul_const,mul_assoc] using hy.integral_prod_left
  · rw [← h₀,← integral_sub (hX hi) (hX hm)]
    refine abs_integral_le_integral_abs.trans ((integral_mono ((hX hi).sub (hX hm)).abs
      hp.integrable.abs (fun p => ?_)).trans hp.bound)
    rw [Pi.sub_apply,← sub_mul,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hx.unit _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
