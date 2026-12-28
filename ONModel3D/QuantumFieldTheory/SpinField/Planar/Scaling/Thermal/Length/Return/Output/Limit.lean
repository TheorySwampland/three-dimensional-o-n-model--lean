module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Output.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Output.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Output.Bare

/-! At fixed remote radius only finitely many matrix entries enter
the endpoint reading. Take their limits along one selected stage for
all assignments, including both moving marks. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Output

open FirstZero.Orbit (stage)

open Collision Filter QFTInfra.Foundation
open FirstZero.Return (Tail)
open Collision.Signal (endpointAt pair_eq_at)
open Cloud (Stage)
open NonGaussian.Harmonic.Spatial (point)
open scoped Topology

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {U : Tail}

theorem empty_limit_at (h : SampleAt ν S z μ Γ U) {R : ℝ} (hr : 10 ≤ R)
    (k : ℕ) (s : ℝ) :
    Tendsto (fun a : Stage => endpointAt (ν a.2) z Γ k s R a [] []) (stage U : Filter Stage)
      (𝓝 (emptyAt U ν z Γ k s R)) :=
  endpoint_limit_at U h.free z Γ (R := R) (by linarith only [hr]) k s (fun _ => []) (fun _ => [])
    (G := continuumAt U ν z Γ R [] []) (bare_empty_at h hr)

theorem pair_limit_at (h : SampleAt ν S z μ Γ U) {R : ℝ} (hr : 10 ≤ R)
    (k : ℕ) (s : ℝ) {x y : Point 2} {i j : Stage → Site}
    (hx : 0 < x 0 ∧ x 0 < 1 ∧ ‖x‖ ≤ 2) (hy : 0 < y 0 ∧ y 0 < 1 ∧ ‖y‖ ≤ 2)
    (hne : x ≠ y)
    (hi : Tendsto (fun a : Stage => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x))
    (hj : Tendsto (fun a : Stage => point a.2 (j a)) (stage U : Filter Stage) (𝓝 y)) :
    Tendsto (fun a : Stage => Signal.pairAt (ν a.2) z Γ k s R a (i a) (j a)) (stage U : Filter Stage)
      (𝓝 (markedAt U ν z Γ k s R x y)) := by
  simp only [pair_eq_at, markedAt, Finset.mul_sum]
  refine tendsto_finsetSum _ fun c _ => tendsto_finsetSum _ fun d _ => ?_
  exact endpoint_limit_at U h.free z Γ (R := R) (by linarith only [hr]) k s
    (fun a => [(c,i a),(d,j a)]) (fun a => [(!c,i a),(!d,j a)])
    (G := continuumAt U ν z Γ R [(c,x),(d,y)] [(!c,x),(!d,y)])
    (bare_pair_at h hr hx hy hne hi hj c d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Output
