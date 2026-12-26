module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output.Bare
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.Limit.Contract
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.Main

/-! At fixed remote radius only finitely many matrix entries enter
the endpoint reading. Take their limits along one selected stage for
all assignments, including both moving marks. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open Collision.Signal (Matrix bare bareAt endpoint endpointAt contract tendsto_contract
  main_eq_at pair_eq_at)
open Cloud (Stage)
open Collision.Projection (lead tail)
open NonGaussian.Harmonic.Spatial (point)
open Replica.Free (Legs)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {Γ : Ring.Gauge} {U : Tail}

theorem endpoint_limit_at (U : Tail) (hν : IsFreeBoundaryState NonGaussian.betaChi ν)
    (z : UnitFn) (Γ : Ring.Gauge) {R : ℝ} (hr : 0 < R) (k : ℕ) (s : ℝ)
    (P N : Stage → Legs) {G : Matrix}
    (ht : ∀ c i j l, Tendsto (fun a => bareAt ν z Γ R a (P a) (N a) c i j l)
      (stage U : Filter Stage) (𝓝 (G c i j l))) :
    Tendsto (fun a => endpointAt ν z Γ k s R a (P a) (N a)) (stage U : Filter Stage)
      (𝓝 (Projection.coefficient k * contract k (lead s) (tail s) G)) := by
  have hc := tendsto_contract (F := fun a => bareAt ν z Γ R a (P a) (N a)) (G := G)
    k (lead s) (tail s) ht
  exact (hc.const_mul (Projection.coefficient k)).congr fun a =>
    (main_eq_at hν z Γ hr k (lead s) (tail s) a (P a) (N a)).symm

theorem empty_limit_at (h : SampleAt ν S z μ Γ U) {R : ℝ} (hr : 10 ≤ R)
    (k : ℕ) (s : ℝ) :
    Tendsto (fun a => endpointAt ν z Γ k s R a [] []) (stage U : Filter Stage)
      (𝓝 (emptyAt U ν z Γ k s R)) :=
  endpoint_limit_at U h.free z Γ (R := R) (by linarith only [hr]) k s (fun _ => []) (fun _ => [])
    (G := continuumAt U ν z Γ R [] []) (bare_empty_at h hr)

theorem pair_limit_at (h : SampleAt ν S z μ Γ U) {R : ℝ} (hr : 10 ≤ R)
    (k : ℕ) (s : ℝ) {x y : Point 2} {i j : Stage → Site}
    (hx : 0 < x 0 ∧ x 0 < 1 ∧ ‖x‖ ≤ 2) (hy : 0 < y 0 ∧ y 0 < 1 ∧ ‖y‖ ≤ 2)
    (hne : x ≠ y)
    (hi : Tendsto (fun a : Stage => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x))
    (hj : Tendsto (fun a : Stage => point a.2 (j a)) (stage U : Filter Stage) (𝓝 y)) :
    Tendsto (fun a => Signal.pairAt ν z Γ k s R a (i a) (j a)) (stage U : Filter Stage)
      (𝓝 (markedAt U ν z Γ k s R x y)) := by
  simp only [pair_eq_at, markedAt, Finset.mul_sum]
  refine tendsto_finsetSum _ fun c _ => tendsto_finsetSum _ fun d _ => ?_
  exact endpoint_limit_at U h.free z Γ (R := R) (by linarith only [hr]) k s
    (fun a => [(c,i a),(d,j a)]) (fun a => [(!c,i a),(!d,j a)])
    (G := continuumAt U ν z Γ R [(c,x),(d,y)] [(!c,x),(!d,y)])
    (bare_pair_at h hr hx hy hne hi hj c d)

theorem endpoint_limit (U : Tail) (h : Regular ν z Δ) {R : ℝ} (hr : 0 < R) (k : ℕ) (s : ℝ)
    (P N : Stage → Legs) {G : Matrix}
    (ht : ∀ c i j l, Tendsto (fun a => bare ν z Δ R a (P a) (N a) c i j l)
      (stage U : Filter Stage) (𝓝 (G c i j l))) :
    Tendsto (fun a => endpoint ν z Δ k s R a (P a) (N a)) (stage U : Filter Stage)
      (𝓝 (Projection.coefficient k * contract k (lead s) (tail s) G)) :=
  endpoint_limit_at U h.free z (Ring.homogeneous Δ) hr k s P N ht

theorem empty_limit (h : Sample ν S z μ Δ U) {R : ℝ} (hr : 10 ≤ R)
    (k : ℕ) (s : ℝ) :
    Tendsto (fun a => endpoint ν z Δ k s R a [] []) (stage U : Filter Stage)
      (𝓝 (empty U ν z Δ k s R)) :=
  empty_limit_at h.general hr k s

theorem pair_limit (h : Sample ν S z μ Δ U) {R : ℝ} (hr : 10 ≤ R)
    (k : ℕ) (s : ℝ) {x y : Point 2} {i j : Stage → Site}
    (hx : 0 < x 0 ∧ x 0 < 1 ∧ ‖x‖ ≤ 2) (hy : 0 < y 0 ∧ y 0 < 1 ∧ ‖y‖ ≤ 2)
    (hne : x ≠ y)
    (hi : Tendsto (fun a : Stage => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x))
    (hj : Tendsto (fun a : Stage => point a.2 (j a)) (stage U : Filter Stage) (𝓝 y)) :
    Tendsto (fun a => Signal.pair ν z Δ k s R a (i a) (j a)) (stage U : Filter Stage)
      (𝓝 (marked U ν z Δ k s R x y)) :=
  pair_limit_at h.general hr k s hx hy hne hi hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output
