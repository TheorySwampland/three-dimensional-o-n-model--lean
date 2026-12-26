module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test.Taylor.Lift
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Taylor

/-! The first-order expansion is uniform on the selected stages.
The remote factor cancels before either endpoint vector is bounded. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test

open Collision Filter
open Return (Tail)
open Cloud (Stage mesh_limit)
open Collision.Ring (Stack factor)
open Collision.Projection (base main)
open Collision.Evolution (Budget)
open Collision.Probe (Taylor Difference expansion slot applyMap cancel)

variable {ν : State} {z : UnitFn} {Δ : ℝ}

theorem taylor (U : Tail) {Q : Budget ν z Δ} (W : Peak.Windows) (k : ℕ)
    (hc : factor Δ W.r ≤ Q.C) (hQ : 1 ≤ Q.T) {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R t : ℝ}, 10 ≤ R → Q.M * |t| ≤ 1/16 →
      ∀ᶠ a in (stage U : Filter Stage), ∀ v w : ℝ × ℝ,
        Evolution.size v ≤ M → Evolution.size w ≤ M →
        Taylor W a.2 (main ν z Δ (base W t) k R v w a)
          (main ν z Δ Stack.empty k R v w a) t (C * t^2) := by
  obtain ⟨C,hC,he⟩ := expansion (Q := Q) W k hc hQ
  have hcoef := Projection.coefficient_pos k
  refine ⟨8 * Projection.coefficient k * M^2 * C, by positivity, ?_⟩
  intro R t hr ht
  have hR : 0 < R := by linarith only [hr]
  filter_upwards [(mesh_limit.mono_left (cluster_le U)).eventually (he hr ht),
    lift_difference U ν z Δ (base W t) Stack.empty k hR W] with a ha hl v w hv hw
  have hd : Difference W a.2 (main ν z Δ (base W t) k R v w a)
      (main ν z Δ Stack.empty k R v w a) t
      (Projection.coefficient k / Projection.unit Δ R k *
        (2 * Evolution.size v * (2 * Evolution.size w * (C * Projection.unit Δ R k * t^2)))) := by
    intro P N hp
    let L := slot P N
    let J := L + t • L.comp (applyMap W a.2)
    exact hl v w L J _ fun X Y hXY => ha hXY P N hp
  have hb := cancel hM hC hR Δ t k hv hw
  exact ⟨hd.taylor.1.trans hb,hd.taylor.2.trans hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test
