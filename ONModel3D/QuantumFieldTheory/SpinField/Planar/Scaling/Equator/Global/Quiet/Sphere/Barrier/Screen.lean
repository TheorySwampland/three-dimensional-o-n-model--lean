module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Geometric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Shield
import Mathlib.Tactic.Linarith

/-! Arbitrary inverse-power attenuation in a single realized law,
with the two tests priced at their actual vacuum norms. The source
only needs a positive floor in the indicated Euclidean ball. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier

open Critical Critical.Interaction NonGaussian MeasureTheory Filter Set
open Collision (Window)
open Probe (transverse valued measured)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {u : ℕ → ℕ} {p : RealTest} {Q : FieldLaw 2} {δ ε Δ : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : Uniqueness.Realizes ν S p u Q) (hs : Scales Q Δ)
    (hc : Conformal (Magnetic.kernel Q) Δ)

private theorem diagonal {c : ℝ} (hu : Stress.UnitCovariance (Q.map fun x => c • x) Δ)
    (f : RealTest) : transverse (Q.map fun x => c • x) 0 f f = ‖valued hu f‖^2 := by
  rw [Probe.transverse_at_zero hu,← Probe.valued_inner hu,real_inner_self_eq_norm_sq]

include hν hS hp h hs hc

theorem screen (hδ : 0 < δ) (m : ℕ) :
    let hu := (calibrate hν hS hp h.cluster hs).2.1
    let M := Rigid.normalizedLaw Q
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      ∀ {a f g : RealTest}, Window a → Window f → Window g →
        (∀ x, 2 < ‖x‖ → f x = 0) →
        (∀ x, radius x ≤ R → δ ≤ a x) → (∀ x, radius x ≤ R → g x = 0) →
        transverse M a f g ≤ C / R^m * ‖valued hu f‖ * ‖valued hu g‖ := by
  intro hu M
  obtain ⟨ε,hε,hp'⟩ := Power.choose m
  obtain ⟨q,hq,hr⟩ := geometric hν hS hp h (reflected hν hS hp h hs hc) hδ hε
  obtain ⟨C,hC,hh⟩ := hp' q hq
  refine ⟨C*2^m,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*(q:ℝ)),eventually_gt_atTop 0] with R hR h₀
  obtain ⟨n,hn,he⟩ := hh (R/2) (by linarith only [hR])
  intro a f g ha hf hg hi hb ho
  have ht (x) (hx : ‖x‖ ≤ ((1024^n*q : ℕ):ℝ)) : radius x ≤ R := by
    linarith only [Collision.Ring.radius_le_two_norm x,hx,hn]
  have hy := hr n ha hf hg hi (fun x hx => hb x (ht x hx)) (fun x hx => ho x (ht x hx))
  rw [Rigid.normalizedLaw,diagonal hu f,diagonal hu g] at hy
  rw [div_pow R 2 m,div_div_eq_mul_div] at he
  have hz := hy.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (sq_nonneg _)) (sq_nonneg _))
  exact Power.bound hz ⟨sq_nonneg _,le_rfl⟩ ⟨sq_nonneg _,le_rfl⟩
    (norm_nonneg _) (norm_nonneg _) (by positivity) h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier
