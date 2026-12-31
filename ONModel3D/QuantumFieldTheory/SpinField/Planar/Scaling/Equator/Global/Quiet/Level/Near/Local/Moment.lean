module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Local.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Flux.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Estimate the exponential moments of a centered local change and
the second moment of the narrow observation. All random variables
remain in the original realization of the magnetic field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Local

open Critical Critical.Interaction NonGaussian Filter MeasureTheory Real Set
open Collision (State)
open QFTInfra.Foundation (Point)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Sphere (whole)
open Sphere.Probe (valued)
open Ward (atField Positive)

variable {ν : State} {S : LatticeFamily} {p f : RealTest} {P Q : FieldLaw 2}
    {x : Point 2} {c Δ s A T L t ε : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)
    (hc : Stress.ConformalLaw (Rigid.normalizedLaw Q) Δ)
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)

local notation "u₀" => And.left (And.right (Sphere.calibrate hν hS hp hQ hd))

structure Ready (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (T A s L : ℝ) : Prop where
  nonneg : 0 ≤ A
  fit : 4*L*A ≤ T
  cost : 2 * size hu (4*L*A) s ^ 2 ≤ 1

def observation (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (T ε : ℝ) := 1 + Band.pressure hu T + ε^(-Δ) * ‖reading hu (Mean.sample one_pos 0)‖

theorem observation_pos (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (T : ℝ) (hε : 0 < ε) : 0 < observation hu T ε := by
  unfold observation Band.pressure
  positivity

theorem sample_le (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hh : 0 ≤ Δ) (T : ℝ) (hε : 0 < ε) (x : Point 2) :
    Response.slope hu T (Mean.sample hε x) ≤ Band.pressure hu T := by
  have h := Mean.scalar_bound hu hh T (Mean.sample_window hε x)
  rwa [Mean.sample_mass,mul_one] at h

include hc hz in
theorem change (hT : 0 ≤ T) (hs : 0 < s) (hA : 0 ≤ A) (h : Small Δ x s A f)
    (ht : |t| * A ≤ T) (hb : 2 * size u₀ (|t| * A) s ^ 2 ≤ 1) :
    Response.Change (Q.toMeasure.tilted (fun w => T*whole u₀ w)) 1
      (fun w => t * reading u₀ f w) := by
  have hΔ := (Sphere.calibrate hν hS hp hQ hd).1
  obtain ⟨a,b,ha,hb',he,hfit,h₁,h₂⟩ := decompose u₀ hc (by linarith only [hΔ.2])
    (mul_nonneg (abs_nonneg t) hA) hs (h.scale t)
  have hv := Response.compact_change hz hν hS hp hQ hd hc hT ha hb' (fun y =>
    (hfit y).trans (mul_le_mul_of_nonneg_right ht (Sphere.weight_pos _ _).le))
  have hn : ‖valued u₀ a‖^2 + ‖valued u₀ b‖^2 ≤ 1 :=
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
      (pow_le_pow_left₀ (norm_nonneg _) h₂ 2)).trans (by rwa [← two_mul])
  refine (hv.mono hn).congr ((tilted_absolutelyContinuous _ _).ae_le ?_)
  change ⇑(reading u₀ a - reading u₀ b : Lp ℝ 2 Q.toMeasure) =ᵐ[Q.toMeasure]
    fun w => t * reading u₀ f w
  rw [reading_sub,← he,show reading u₀ (t • f) = t • reading u₀ f from
    map_smul (Stack.readLinear u₀) _ _]
  exact Lp.coeFn_smul t _

include hc hz in
theorem moment (hP : P.toMeasure = Q.toMeasure.tilted (fun w => T * whole u₀ w))
    (hT : 0 ≤ T) (hs : 0 < s) (hL : 1 ≤ L) (hr : Ready u₀ T A s L) (h : Small Δ x s A f) :
    Interpolate.Moment P.toMeasure L (Flux.shift P (reading u₀ f)) := by
  have h₀ : 0 < 4*L := by linarith only [hL]
  have hm (t : ℝ) (ht : |t| = 4*L) : Response.Change P.toMeasure 1 (fun w => t * reading u₀ f w) := by
    rw [hP]
    exact change hν hS hp hQ hd hc hz hT hs hr.nonneg h (by rw [ht]; exact hr.fit)
      (by rw [ht]; exact hr.cost)
  have h₁ := (hm (4*L) (abs_of_pos h₀)).exponential
  have h₂ := (hm (-(4*L)) (by rw [abs_neg,abs_of_pos h₀])).exponential
  have hac : P.toMeasure ≪ Q.toMeasure := hP ▸ tilted_absolutelyContinuous _ _
  exact Interpolate.moment hL (((Lp.aestronglyMeasurable _).mono_ac hac).sub
    aestronglyMeasurable_const) h₁.1 h₂.1 h₁.2 h₂.2

include hc hz in
theorem probe (hP : P.toMeasure = Q.toMeasure.tilted (fun w => T * whole u₀ w))
    (hT : 0 ≤ T) (hε : 0 < ε) (x : Point 2) :
    Tame P.toMeasure rate (observation u₀ T ε * Response.scaleFactor) (reading u₀ (Mean.sample hε x)) := by
  have hΔ := (Sphere.calibrate hν hS hp hQ hd).1
  rw [hP]
  refine Response.window hν hS hp hQ hd hz hc hT (Mean.sample_window hε x)
    (observation_pos u₀ T hε) ((sample_le u₀ hΔ.1.le T hε x).trans ?_) ?_
  · unfold observation
    exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))
  change ‖reading u₀ (Mean.sample hε x)‖ ≤ _
  rw [Screen.sample_price u₀ hc hε x,observation]
  exact le_add_of_nonneg_left (add_nonneg zero_le_one (abs_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Local
end
