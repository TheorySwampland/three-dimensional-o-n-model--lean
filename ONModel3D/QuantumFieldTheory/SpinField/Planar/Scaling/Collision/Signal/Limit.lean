module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.Limit.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.Main
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.Bare

/-! Pass the empty stack to the common point-splitting limit at a
fixed remote radius. In the marked case each replica allocation uses
the same two moving sites. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal

open Filter QFTInfra.Foundation
open Cloud (Stage cluster)
open Collision.Projection (coefficient lead tail)
open NonGaussian.Harmonic.Spatial (point)
open Replica.Free (Legs)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {b : ℕ → ℝ}

theorem endpoint_limit (h : Regular ν z Δ) {R : ℝ} (hr : 0 < R) (k : ℕ) (s : ℝ)
    (P N : Stage → Legs) {G : Matrix}
    (ht : ∀ c i j l, Tendsto (fun a => bare ν z Δ R a (P a) (N a) c i j l)
      (cluster : Filter Stage) (𝓝 (G c i j l))) :
    Tendsto (fun a => endpoint ν z Δ k s R a (P a) (N a)) (cluster : Filter Stage)
      (𝓝 (coefficient k * contract k (lead s) (tail s) G)) := by
  have hc := tendsto_contract (F := fun a => bare ν z Δ R a (P a) (N a)) (G := G)
    k (lead s) (tail s) ht
  exact (hc.const_mul (coefficient k)).congr fun a =>
    (main_eq h hr k (lead s) (tail s) a (P a) (N a)).symm

theorem empty_limit (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b) {R : ℝ} (hr : 10 ≤ R)
    (k : ℕ) (s : ℝ) :
    Tendsto (fun a => endpoint ν z Δ k s R a [] []) (cluster : Filter Stage)
      (𝓝 (empty ν z Δ k s R)) :=
  endpoint_limit h.toRegular (R := R) (by linarith only [hr]) k s (fun _ => []) (fun _ => [])
    (G := continuum ν z Δ R [] []) (bare_empty h hg hu hb hr)

theorem pair_limit (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b) {R : ℝ} (hr : 10 ≤ R)
    (k : ℕ) (s : ℝ) {x y : Point 2} {i j : Stage → Site}
    (hx : 0 < x 0 ∧ x 0 < 1 ∧ ‖x‖ ≤ 2) (hy : 0 < y 0 ∧ y 0 < 1 ∧ ‖y‖ ≤ 2)
    (hne : x ≠ y)
    (hi : Tendsto (fun a : Stage => point a.2 (i a)) (cluster : Filter Stage) (𝓝 x))
    (hj : Tendsto (fun a : Stage => point a.2 (j a)) (cluster : Filter Stage) (𝓝 y)) :
    Tendsto (fun a => pair ν z Δ k s R a (i a) (j a)) (cluster : Filter Stage)
      (𝓝 (marked ν z Δ k s R x y)) := by
  refine tendsto_marked fun c d => ?_
  exact endpoint_limit h.toRegular (R := R) (by linarith only [hr]) k s
    (fun a => [(c,i a),(d,j a)]) (fun a => [(!c,i a),(!d,j a)])
    (G := continuum ν z Δ R [(c,x),(d,y)] [(!c,x),(!d,y)])
    (bare_pair h hg hu hb hr hx hy hne hi hj c d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal
