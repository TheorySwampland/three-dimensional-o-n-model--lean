module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Wall.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Integral
import Mathlib.Tactic.Ring

/-! A bounded exterior test can be moved into the velocity of
the raw table for the noise contraction. The change leaves all
positions, signals and labels fixed. -/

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

open Detector (picked position position_eq factor)
open Response.Probe (FiniteMoment)

def weighted (T : Grid.Table I) (X : Observable) : Grid.Table I :=
  {T with velocity := fun i b j σ => T.velocity i b j σ * X σ}

omit [Fintype I] in
theorem weighted_finite (ht : FiniteMoment ν T) (hx : WallTest r X) :
    FiniteMoment ν (weighted T X) := by
  refine ⟨ht.signal,fun i b j => ?_⟩
  exact (ht.velocity i b j).abs.bound ((ht.velocity i b j).measurable.mul hx.measurable)
    fun σ => by rw [weighted,abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hx.unit _)

omit [Fintype I] in
theorem weighted_picked (T : Grid.Table I) (X : Observable) (J : Chain.Jet)
    (e : Fin n ↪ I × Fin 2) (k : Fin n) (σ : SpinConfiguration 2) :
    picked (weighted T X) J e k σ = picked T J e k σ * X σ := by
  simp only [picked,weighted,Chain.Detector.change,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem weighted_score (ht : FiniteMoment ν T) (hx : WallTest r X)
    (i : I) (b : Chain.Label) (e : Fin n ↪ I × Fin 2) (c : ℝ) :
    (∫ p, rawScore T.signal T.velocity i b p * mark T e c p * X p.1 ∂(joint ν I).toMeasure) =
      ∫ p, sampledScore ν T.signal (weighted T X).velocity i b p * mark T e c p
        ∂(joint ν I).toMeasure := by
  have hw := weighted_finite ht hx
  have hz := Posterior.raw_score (S := T.signal)
    (fun j => (hw.velocity i b j).integrable)
  have he : (fun p : Sample I => rawScore T.signal T.velocity i b p * mark T e c p * X p.1) =
      fun p => score T.signal (weighted T X).velocity (output T.signal p) i b p.1 *
        ((∏ k, output T.signal p (e k)) - c) := by
    funext p
    simp only [rawScore_eq,mark,score,output,weighted,add_sub_cancel_left,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  have h := Detector.raw_score ht.signal hw.velocity i b e
  have hi : Integrable (fun p => score T.signal (weighted T X).velocity (output T.signal p)
      i b p.1) (joint ν I).toMeasure := hz.1
  have he₀ : (∫ p, score T.signal (weighted T X).velocity (output T.signal p) i b p.1
      ∂(joint ν I).toMeasure) = 0 := hz.2
  simp only [mul_sub]
  rw [integral_sub h.1 (hi.mul_const c),integral_mul_const,h.2,he₀,zero_mul,sub_zero]
  exact (Detector.centered_score ht.signal hw.velocity i b e c).2.symm

theorem position_sum (ht : FiniteMoment ν T) (hx : WallTest r X)
    (J : Chain.Jet) (e : Fin n ↪ I × Fin 2) (c : ℝ) :
    (∫ p, position T J ν e c p * X p.1 ∂(joint ν I).toMeasure) =
      ∑ i, ∑ b, factor T J i b *
        ∫ p, sampledScore ν T.signal T.velocity i b p * mark T e c p * X p.1
          ∂(joint ν I).toMeasure := by
  let μ := (joint ν I).toMeasure
  let F (i : I) (b : Chain.Label) (p : Sample I) :=
    sampledScore ν T.signal T.velocity i b p * mark T e c p * X p.1
  have hi (i b) : Integrable (F i b) μ :=
    (Detector.centered_score ht.signal ht.velocity i b e c).1.mul_bdd
      (hx.measurable.comp measurable_fst).aestronglyMeasurable (c := 1)
      (.of_forall fun p => by rw [Real.norm_eq_abs]; exact hx.unit _)
  have heq : (fun p => position T J ν e c p * X p.1) =
      fun p => ∑ i, ∑ b, factor T J i b * F i b p := by
    funext p
    simp only [position,Chain.Table.positionSum,Chain.Table.read,Finset.sum_mul,mul_assoc,F,mark]
    rfl
  rw [heq,integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun b _ => (hi i b).const_mul (factor T J i b)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun b _ => (hi i b).const_mul (factor T J i b))]
  simp only [integral_const_mul,F,μ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
