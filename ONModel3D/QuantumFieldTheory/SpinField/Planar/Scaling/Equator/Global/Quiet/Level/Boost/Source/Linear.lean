module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Source.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Polar.Clip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Obtain a common exponential moment for signed ray readings by
writing each as the difference of two positive windows dominated
by twice the same majorant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source

open Critical Filter MeasureTheory Set Real NonGaussian
open Critical.Interaction (radius)
open Critical.Rotation (Plane)
open QFTInfra.Foundation (Point)
open Recovery.Plane (future)
open scoped Topology ContDiff

open Rigid.Special.Axis.Margin (slabTest slabTime)
open Rigid.Special.Axis.Reading (event)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {c Δ A B σ : ℝ} {F : Point 2 → ℝ} {Y : ℝ → Lp ℝ 2 Q.toMeasure}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1)
variable {f g : Plane → ℝ} {X Z : Lp ℝ 2 Q.toMeasure}

include hν hS hp hQ hu

theorem linear (h : RayReading hm c f X) (k : RayReading hm c g Z) (a b : ℝ) :
    RayReading hm c (a • f + b • g) (a • X + b • Z) := by
  obtain ⟨_,hf,_⟩ := id h
  obtain ⟨_,hg,_⟩ := id k
  have hs : ContDiff ℝ ∞ (a • f + b • g) :=
    (hf.smooth.const_smul a).add (hg.smooth.const_smul b)
  have hc : HasCompactSupport (a • f + b • g) :=
    (hf.compact.smul_left (f := fun _ => a)).add (hg.compact.smul_left (f := fun _ => b))
  obtain ⟨U,hU⟩ := exists_ray hν hS hp hQ hm c hs hc
  suffices U = a • X + b • Z by rwa [← this]
  refine tendsto_nhds_unique (hU.limit hu hs hc)
    ((((h.limit hu hf.smooth hf.compact).const_smul a).add
      ((k.limit hu hg.smooth hg.compact).const_smul b)).congr fun n => ?_)
  have he : slabTest n hs hc =
      a • slabTest n hf.smooth hf.compact + b • slabTest n hg.smooth hg.compact := by
    refine SchwartzMap.ext fun x => ?_
    change slabTime n (event x).1 * (a * f (event x).2 + b * g (event x).2) =
      a * (slabTime n (event x).1 * f (event x).2) + b * (slabTime n (event x).1 * g (event x).2)
    ring
  rw [he]
  exact (show Stack.readLinear hu _ = _ from
    (map_add (Stack.readLinear hu) (a • slabTest n hf.smooth hf.compact)
      (b • slabTest n hg.smooth hg.compact)).trans
      (congrArg₂ (· + ·) (map_smul (Stack.readLinear hu) _ _) (map_smul (Stack.readLinear hu) _ _))).symm

theorem quotient_reading (hY : ∀ θ, RayReading hm c (leaf 1 F θ) (Y θ)) (θ φ : ℝ) :
    RayReading hm c (quotient F θ φ) ((θ-φ)⁻¹ • (Y θ - Y φ)) := by
  simpa only [quotient,smul_add,smul_neg,neg_smul,sub_eq_add_neg] using
    linear hν hS hp hQ hu (hY θ) (hY φ) (θ-φ)⁻¹ (-(θ-φ)⁻¹)

include hΔ

theorem signed (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (h : RayReading hm c f X) (k : RayReading hm c g Z)
    (hA : 0 ≤ A) (hb : ∀ p, |f p| ≤ g p) (hg : ∀ p, g p ≤ A * base (3-Δ) p)
    (hσ : 0 < σ) (hs : (2*A)^2 * size Δ ≤ σ^2) :
    Tame Q.toMeasure rate (2*σ) X := by
  have hk : ∀ p, g p ≤ 2*A*base (3-Δ) p := fun p => (hg p).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hA]) (base_nonneg _ _))
  have hn (p) : 0 ≤ g p := (abs_nonneg _).trans (hb _)
  have h₁ := RayReading.tame hu hr hΔ k (by positivity) hn hk hσ hs
  have h₂ : RayReading hm c (f+g) (X+Z) := by
    simpa only [one_smul] using linear hν hS hp hQ hu h k 1 1
  have h₃ := RayReading.tame hu hr hΔ h₂ (by positivity : 0 ≤ 2*A)
    (fun p => neg_le_iff_add_nonneg.mp (abs_le.mp (hb p)).1) (fun p => by
      rw [Pi.add_apply,mul_assoc]
      linarith only [(abs_le.mp (hb p)).2,hg p]) hσ hs
  refine (Tame.add rate_pos h₃ (Polar.tame_neg h₁)).congr ?_
  filter_upwards [Lp.coeFn_add X Z,Lp.coeFn_neg Z] with w ha he
  simp only [ha,he,Pi.add_apply,Pi.neg_apply,add_neg_cancel_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source
end
