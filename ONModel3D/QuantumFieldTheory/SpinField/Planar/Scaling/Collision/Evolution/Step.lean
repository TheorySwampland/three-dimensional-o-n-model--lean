module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Front
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Read

/-! Expand a single innermost shell at a fixed positive radius.
The lattice event is uniform over all fresh exterior words and every
realization of the central sample, so averaging retains the same error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution

open Filter
open Cloud (Stage cluster cluster_le mesh_limit)
open Collision.Ring (Stack)
open Replica.Free (Legs)
open Vertical (center ringAt)

variable {ν : State} {z : UnitFn} {Δ : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack} {c : ℝ}

theorem single_step (hs : Fits Q A S) (hc : Room A S c) {e : Bool} {r t : ℝ}
    (hr : 0 < r) (hrc : r ≤ c) (hp : Fits Q A (add S e Δ t r)) (i j d : ℕ) :
    ∀ᶠ a in (cluster : Filter Stage), ∀ {P N : Legs}, Fresh A e c a.2 P N →
      i + j + P.length + N.length ≤ d →
      |read ν z (add S e Δ t r) e a P N i j -
        (read ν z S e a P N i j + t * test ν z S a.2 P N (Vertical.marked e Δ r a i j))| ≤
        cost Q A d * t ^ 2 := by
  have hv : (S.push r (ringAt e Δ r) t).Valid Δ Q.C Q.M Q.T Q.η := hp.strong.toPlan
  have hρ : ∀ v ∈ ({A.ρ} : Finset ℝ), 0 < v := by simpa using A.pos
  have ht := hv.step Q.regular Q.grid Q.capacity hρ
  have hnear := ((Cloud.smooth_spot (center e)).mono cluster_le).located (r/16) (by positivity)
  filter_upwards [(mesh_limit.mono_left cluster_le).eventually ht, hnear]
    with a ha hn P N hf hd
  rw [read, read, Vertical.marked, test_power, test_power, test_raise]
  refine draw_error (Cloud.cube_prob ..) fun U hlen hU => ?_
  have hfront := front hs hc hr hrc hp hf (U := U) (fun l hl => (hn _ (hU l hl)).le)
  have hP : (U ++ P).length ≤ d := by rw [List.length_append]; omega
  have hN : N.length ≤ d := by omega
  have hR : Ring.Range {A.ρ} (fun _ => A.ρ) := fun _ => Finset.mem_singleton_self _
  exact (ha hR hfront hP hN).trans (cost_bound Q A t hP hN)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution
