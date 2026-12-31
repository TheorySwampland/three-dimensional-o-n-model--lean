module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Response.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply the centered exponential estimate to any pair of
nonnegative upper sources. The negative part times the chosen
coupling needs to fit under the full background. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Response

open Critical Critical.Interaction Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open NonGaussian (betaChi)
open Collision (Window State)
open Sphere (whole)
open Sphere.Probe (valued smul_window)
open Planar.Recovery.Plane (future)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open scoped Topology

variable {Q : FieldLaw 2} {Δ T A B t K : ℝ}
    {F G : Point 2 → ℝ} {X Y : Lp ℝ 2 Q.toMeasure}
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    {ν : State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)

include hz hν hS hp hQ hd in
theorem change_upper (hc : Stress.ConformalLaw (Rigid.normalizedLaw Q) Δ)
    (hT : 0 ≤ T) (ht : 0 ≤ t) (hfit : t*B ≤ T)
    (hf : Upper (3-Δ) A F) (hg : Upper (3-Δ) B G)
    (hx : DensityReads (Sphere.calibrate hν hS hp hQ hd).2.1 (future.indicator F) X)
    (hy : DensityReads (Sphere.calibrate hν hS hp hQ hd).2.1 (future.indicator G) Y)
    (hk : t^2 * (‖X‖^2 + ‖Y‖^2) < K) :
    let u := (Sphere.calibrate hν hS hp hQ hd).2.1
    Change (Q.toMeasure.tilted (fun w => T * whole u w)) K (fun w => t * (X-Y : Lp ℝ 2 Q.toMeasure) w) := by
  intro u
  have h := Sphere.calibrate hν hS hp hQ hd
  let f := fun n => t • hf.cut n
  let g := fun n => t • hg.cut n
  have h₁ : Tendsto (fun n => valued u (f n)) atTop (𝓝 (t • X)) := by
    refine ((hx.limit h.1 hf.exhaust).const_smul t).congr fun n => ?_
    exact (MirrorCap.Mean.valued_smul u _ _).symm
  have h₂ : Tendsto (fun n => valued u (g n)) atTop (𝓝 (t • Y)) := by
    refine ((hy.limit h.1 hg.exhaust).const_smul t).congr fun n => ?_
    exact (MirrorCap.Mean.valued_smul u _ _).symm
  have h₃ : ‖t • X‖^2 + ‖t • Y‖^2 < K := by
    rw [norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,sq_abs,← mul_add]
    exact hk
  obtain ⟨n,hn⟩ := eventually_atTop.1
    (((h₁.norm.pow 2).add (h₂.norm.pow 2)).eventually_lt_const h₃)
  have h₄ := (h₁.sub h₂).comp (tendsto_add_atTop_nat n)
  rw [← smul_sub] at h₄
  refine (tilted_limit u h.2.2 h.1 hz (T := T) (K := K) ?_ h₄).congr
    ((tilted_absolutelyContinuous _ _).ae_le (Lp.coeFn_smul t (X-Y)))
  intro i
  refine (compact_change hz hν hS hp hQ hd hc hT (smul_window ht (hf.exhaust.window (i+n)))
    (smul_window ht (hg.exhaust.window (i+n))) ?_).mono (hn (i+n) (Nat.le_add_left _ _)).le
  intro x
  change t * hg.cut (i+n) x ≤ _
  exact (mul_le_mul_of_nonneg_left (hg.exhaust.le (i+n) x) ht).trans
    ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hfit (Sphere.weight_pos _ _).le))

theorem Change.exponential {μ : Measure (Field 2)} {Z : Field 2 → ℝ}
    (h : Change μ K (fun w => t * Z w)) :
    Integrable (fun w => exp (t * (Z w - ∫ x, Z x ∂μ))) μ ∧
    (∫ w, exp (t * (Z w - ∫ x, Z x ∂μ)) ∂μ) ≤ exp K := by
  have he (w) : t * (Z w - ∫ x, Z x ∂μ) = t * Z w - ∫ x, t * Z x ∂μ := by
    rw [mul_sub,integral_const_mul]
  simp_rw [he]
  exact ⟨h.laplace,h.bound⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Response
end
