module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Front
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Read

/-! For a fixed radius the single-shell error is uniform over the
central packets and the fresh exterior. It therefore passes to each
chosen stage filter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow

open Collision Filter
open Return (Tail)
open Collision.Evolution (Budget Band Fits Room Fresh add read test cost test_power test_raise
  draw_error front cost_bound)
open Cloud (Stage mesh_limit)
open Collision.Ring (Stack)
open Replica.Free (Legs)
open Vertical (center ringAt)

variable {ν : State} {z : UnitFn} {Δ : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack} {c : ℝ}

theorem single_step (U : Tail) (hs : Fits Q A S) (hc : Room A S c) {e : Bool} {r t : ℝ}
    (hr : 0 < r) (hrc : r ≤ c) (hp : Fits Q A (add S e Δ t r)) (i j d : ℕ) :
    ∀ᶠ a in (stage U : Filter Stage), ∀ {P N : Legs}, Fresh A e c a.2 P N →
      i + j + P.length + N.length ≤ d →
      |read ν z (add S e Δ t r) e a P N i j -
        (read ν z S e a P N i j + t * test ν z S a.2 P N (Vertical.marked e Δ r a i j))| ≤
        cost Q A d * t ^ 2 := by
  have hv : (S.push r (ringAt e Δ r) t).Valid Δ Q.C Q.M Q.T Q.η := hp.strong.toPlan
  have hρ : ∀ v ∈ ({A.ρ} : Finset ℝ), 0 < v := by simpa using A.pos
  have ht := hv.step Q.regular Q.grid Q.capacity hρ
  have hnear := ((Cloud.smooth_spot (center e)).mono (cluster_le U)).located (r/16) (by positivity)
  filter_upwards [(mesh_limit.mono_left (cluster_le U)).eventually ht, hnear]
    with a ha hn P N hf hd
  rw [Evolution.read, Evolution.read, Vertical.marked, test_power, test_power, test_raise]
  refine draw_error (Cloud.cube_prob ..) fun W hlen hW => ?_
  have hfront := front hs hc hr hrc hp hf (U := W) (fun l hl => (hn _ (hW l hl)).le)
  have hP : (W ++ P).length ≤ d := by rw [List.length_append]; omega
  have hN : N.length ≤ d := by omega
  have hR : Ring.Range {A.ρ} (fun _ => A.ρ) := fun _ => Finset.mem_singleton_self _
  exact (ha hR hfront hP hN).trans (cost_bound Q A t hP hN)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow
