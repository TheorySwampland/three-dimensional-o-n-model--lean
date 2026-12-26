module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Eval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Geometry

/-! A bounded moving atom has a center on the common ultrafilter. All
other entries of the positive packet are smooth windows, so their
pairwise collision bounds apply also against the single atom. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open Filter QFTInfra.Foundation
open Cloud (Stage cluster cluster_le Packet atom points spot table)
open NonGaussian.Harmonic.Spatial (point)
open Collision.Ring (factor)
open List (replicate)
open scoped Topology

variable {ν : State} {z : UnitFn} {Δ R : ℝ} {p : Stage → Site}

theorem Moving.limit (hp : Moving p) :
    ∃ x : Point 2, ‖x‖ ≤ 1 ∧ Tendsto (fun a : Stage => point a.2 (p a))
      (cluster : Filter Stage) (𝓝 x) := by
  have ht := Cloud.tendsto_limUnder_of_bounded (U := cluster)
    (f := fun a : Stage => point a.2 (p a)) ⟨1, hp⟩
  exact ⟨_, le_of_tendsto ht.norm hp, ht⟩

theorem Moving.packet (hp : Moving p) (j : ℕ) :
    ∃ x : Point 2, ‖x‖ ≤ 1 ∧ Packet (cluster : Filter Stage)
      (fun a => atom (p a) :: points (replicate j tip) a) (x :: replicate j tip) := by
  obtain ⟨x,hx,ht⟩ := hp.limit
  refine ⟨x,hx,?_⟩
  have hpack : Packet (cluster : Filter Stage)
      (fun a => replicate j (spot tip a) ++ [atom (p a)]) (replicate j tip ++ [x]) := by
    induction j with
    | zero => exact Cloud.packet_atom ht
    | succ j ih =>
      simpa only [List.replicate_succ, List.cons_append] using
        ((Cloud.smooth_spot tip).mono cluster_le).cons ih
  simpa [points] using hpack.reverse

theorem tip_bound (k : ℕ) : ∀ x ∈ replicate k tip, ‖x‖ ≤ 1 := by
  intro x hx
  rw [List.eq_of_mem_replicate hx, tip_norm]

theorem cons_tip_bound {x : Point 2} (hx : ‖x‖ ≤ 1) (j : ℕ) :
    ∀ a ∈ x :: replicate j tip, ‖a‖ ≤ 1 := by
  intro a ha
  exact (List.mem_cons.mp ha).elim (fun e => e.symm ▸ hx) (tip_bound j a)

theorem disjoint_remote {X : List (Point 2)} (hX : ∀ x ∈ X, ‖x‖ ≤ 1) (k : ℕ)
    (hR : 2 ≤ R) : X.Disjoint (replicate k (remote R)) := by
  intro x hx hy
  have hh := hX x hx
  rw [List.eq_of_mem_replicate hy] at hh
  linarith only [hh, le_remote R, hR]

theorem Moving.tendsto_joined (hp : Moving p) (h : Regular ν z Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (j : ℕ) (hR : 2 ≤ R) :
    Tendsto (fun a : Stage => (table ν z a.2 (atom (p a) :: points (replicate j tip) a)
      (points (replicate (j+1) (remote R)) a)).re / factor Δ R ^ (j+1))
      (cluster : Filter Stage) (𝓝 (joined ν z Δ j R p)) := by
  obtain ⟨x,hx,hP⟩ := hp.packet j
  exact (hP.tendsto_coeff ((Cloud.packet_points _).mono cluster_le) h hg
    (disjoint_remote (cons_tip_bound hx j) (j+1) hR)).div_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
