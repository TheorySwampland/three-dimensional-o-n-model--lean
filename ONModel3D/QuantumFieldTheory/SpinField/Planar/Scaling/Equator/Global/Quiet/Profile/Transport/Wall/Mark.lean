module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Wall.Power
import Mathlib.Tactic.Ring

/-! The score and the magnetic output are clipped together.
Only the velocity record needs spatial support. The mark is
a function of the common observation and survives resampling. -/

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

theorem marked_gap (hν : IsFreeBoundaryState betaChi ν)
    (ht : Bounds ν h a B T) (ha : 0 < a) (hB : 1 ≤ B)
    (hv : ∀ i b j, Controlled ν a B (V i b j))
    (i : I) (b : Chain.Label) (e : Fin n ↪ I × Fin 2) (c : ℝ)
    (hs : DependsOn (record T.signal V i b) (A : Set Site))
    (hx : WallTest r X) (hL : 0 < L) :
    |(∫ p, rawScore T.signal V i b p * mark T e c p * X p.1 ∂(joint ν I).toMeasure) -
      (∫ p, sampledScore ν T.signal V i b p * mark T e c p * X p.1 ∂(joint ν I).toMeasure)| ≤
      L * Endpoint.tv ν T.signal A (cubeWall r) + 2 * energy a B c n / L := by
  let F (p : Sample I) := score T.signal V p.2 i b p.1 * ((∏ j, p.2 (e j)) - c)
  have hS := fun u => (ht.signal u).measurable
  have hm : Measurable F :=
    (measurable_raw_test hS (fun i b j => (hv i b j).measurable) i b).mul
      ((Finset.univ.measurable_prod fun j _ =>
        (measurable_pi_apply (e j)).comp measurable_snd).sub_const _)
  have hi (y : I × Fin 2 → ℝ) : Integrable (fun σ => F (σ,y)) ν.toMeasure := by
    have hi' : Integrable (score T.signal V y i b) ν.toMeasure := by
      refine integrable_finsetSum _ fun j _ => ?_
      simp only [sub_mul]
      exact (((hv i b j).window ha hB).integrable.const_mul _).sub
        ((((ht.signal _).window ha hB).mul ((hv i b j).window ha hB)).integrable)
    exact hi'.mul_const ((∏ j, y (e j)) - c)
  have hu (y) : DependsOn (fun σ => F (σ,y)) (A : Set Site) := by
    intro σ τ he
    have h₀ : score T.signal V y i b σ = score T.signal V y i b τ :=
      congrArg (readScore fun j => y (i,j)) (hs he)
    exact congrArg (· * ((∏ j, y (e j)) - c)) h₀
  have he : Posterior.sample ν T.signal F =
      fun p => sampledScore ν T.signal V i b p * mark T e c p := by
    funext p
    change posterior ν T.signal (output T.signal p) (fun σ =>
      score T.signal V (output T.signal p) i b σ * mark T e c p) =
      posterior ν T.signal (output T.signal p) (score T.signal V (output T.signal p) i b) * _
    unfold posterior
    simp only [mul_right_comm _ (mark T e c p),integral_mul_const]
    ring
  have hg := posterior_gap hν hS hm hi hu (raw_square ht ha hB hv i b e c) hx hL
  rw [he] at hg
  exact hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
