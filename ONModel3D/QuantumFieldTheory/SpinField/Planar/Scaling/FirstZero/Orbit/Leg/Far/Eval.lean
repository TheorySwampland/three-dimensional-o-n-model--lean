module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Limit.Moving

/-! A moving atom in the unit ball has a center on the chosen stage.
Appending the smooth tip windows in reverse order keeps the atom
in the packet without requiring the atom itself to be smooth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open Cloud (Stage Packet atom points spot)
open NonGaussian.Harmonic.Spatial (point)
open Pole (tip remote disjoint_remote cons_tip_bound)
open Collision.Ring (factor)
open List (replicate)
open scoped Topology

def Moving (U : Tail) (p : Stage → Site) :=
  ∀ᶠ a in (stage U : Filter Stage), ‖point a.2 (p a)‖ ≤ 1

def joined (U : Tail) (ν : State) (z : UnitFn) (Δ : ℝ) (j : ℕ) (R : ℝ) (p : Stage → Site) :=
  coeff U ν z (fun a => atom (p a) :: points (replicate j tip) a)
    (points (replicate (j+1) (remote R))) / factor Δ R ^ (j+1)

def joinedAt (U : Tail) (ν : State) (z : UnitFn) (Γ : Ring.Gauge) (j : ℕ) (R : ℝ)
    (p : Stage → Site) :=
  coeff U ν z (fun a => atom (p a) :: points (replicate j tip) a)
    (points (replicate (j+1) (remote R))) / Γ.radial R ^ (j+1)

variable {U : Tail} {ν : State} {z : UnitFn} {Δ R : ℝ} {p : Stage → Site}

theorem Moving.packet (hp : Moving U p) (j : ℕ) :
    ∃ x : Point 2, ‖x‖ ≤ 1 ∧ Packet (stage U : Filter Stage)
      (fun a => atom (p a) :: points (replicate j tip) a) (x :: replicate j tip) := by
  have ht := Cloud.tendsto_limUnder_of_bounded (U := stage U)
    (f := fun a : Stage => point a.2 (p a)) ⟨1, hp⟩
  let x := limUnder (stage U : Filter Stage) (fun a : Stage => point a.2 (p a))
  refine ⟨x, le_of_tendsto ht.norm hp, ?_⟩
  have hpack : Packet (stage U : Filter Stage)
      (fun a => replicate j (spot tip a) ++ [atom (p a)]) (replicate j tip ++ [x]) := by
    induction j with
    | zero => exact Cloud.packet_atom ht
    | succ j ih =>
      simpa only [List.replicate_succ, List.cons_append] using
        ((Cloud.smooth_spot tip).mono (cluster_le U)).cons ih
  simpa [points] using hpack.reverse

theorem Moving.tendsto_joined_at (hp : Moving U p) (h : SeparatedBound ν z)
    (Γ : Ring.Gauge) (j : ℕ) (hR : 2 ≤ R) :
    Tendsto (fun a : Stage => (Cloud.table ν z a.2 (atom (p a) :: points (replicate j tip) a)
      (points (replicate (j+1) (remote R)) a)).re / Γ.radial R ^ (j+1))
      (stage U : Filter Stage) (𝓝 (joinedAt U ν z Γ j R p)) := by
  obtain ⟨x,hx,hP⟩ := hp.packet j
  exact (tendsto_coeff_on hP ((Cloud.packet_points _).mono (cluster_le U)) h
    (disjoint_remote (cons_tip_bound hx j) (j+1) hR)).div_const _

theorem Moving.tendsto_joined (hp : Moving U p) (h : Regular ν z Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (j : ℕ) (hR : 2 ≤ R) :
    Tendsto (fun a : Stage => (Cloud.table ν z a.2 (atom (p a) :: points (replicate j tip) a)
      (points (replicate (j+1) (remote R)) a)).re / factor Δ R ^ (j+1))
      (stage U : Filter Stage) (𝓝 (joined U ν z Δ j R p)) := by
  have _ := hg
  exact hp.tendsto_joined_at h.separated (Ring.homogeneous Δ) j hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
end
