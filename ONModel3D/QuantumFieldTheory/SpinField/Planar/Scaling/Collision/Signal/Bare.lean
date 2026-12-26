module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Slab

/-! A single replica sees each moving mark once, with a sign chosen
by its layer. The smooth endpoint and remote groups may have any
multiplicity. Their readings converge along the same lattice filter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal

open Filter QFTInfra.Foundation
open Cloud (Stage cluster cluster_le spot atom smooth_spot Packet packet_atom packet_nil)
open Pole (tip remote)
open Replica (tags)
open Replica.Free (Dose Legs)
open NonGaussian.Harmonic.Spatial (point)
open List (replicate)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ R : ℝ} {b : ℕ → ℝ}

private theorem prepend {P : Stage → List Dose} {X : List (Point 2)}
    (hp : Packet (cluster : Filter Stage) P X) (x : Point 2) (i : ℕ) :
    Packet (cluster : Filter Stage) (fun a => replicate i (spot x a) ++ P a)
      (replicate i x ++ X) := by
  induction i with
  | zero => exact hp
  | succ i ih =>
    simpa only [List.replicate_succ, List.cons_append] using
      ((smooth_spot x).mono cluster_le).cons ih

private theorem bare_limit (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b) (hr : 10 ≤ R)
    {P N : Stage → Legs} {X Y : List (Bool × Point 2)} (c : Bool)
    (hp : Packet (cluster : Filter Stage) (fun a => (tags c (P a)).map atom) (tags c X))
    (hn : Packet (cluster : Filter Stage) (fun a => (tags c (N a)).map atom) (tags c Y))
    (hs : ∀ x ∈ tags c X ++ tags c Y, 0 < x 0 ∧ x 0 < 1 ∧ ‖x‖ ≤ 2)
    (hd : (tags c X ++ tags c Y).Nodup) (i j l : ℕ) :
    Tendsto (fun a => bare ν z Δ R a (P a) (N a) c i j l) (cluster : Filter Stage)
      (𝓝 (continuum ν z Δ R X Y c i j l)) := by
  have hp' := prepend (prepend hp tip j) 0 i
  have hn' := (prepend hn.reverse (remote R) l).reverse
  simp only [List.reverse_append, List.reverse_reverse, List.reverse_replicate] at hn'
  have ht := Peak.resolved h hg hu hb hr hs hd i j l
  have he := Peak.slab_disjoint hr hs hd i j l
  rw [List.append_assoc] at ht he
  have hl := Cloud.Readout.tendsto ht h hg hp' hn' cluster_le he
  simp only [bare, continuum, List.append_assoc]
  exact hl.div_const _

theorem bare_empty (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b) (hr : 10 ≤ R)
    (c : Bool) (i j l : ℕ) :
    Tendsto (fun a => bare ν z Δ R a [] [] c i j l) (cluster : Filter Stage)
      (𝓝 (continuum ν z Δ R [] [] c i j l)) := by
  exact bare_limit h hg hu hb hr (P := fun _ => []) (N := fun _ => []) (X := []) (Y := [])
    c (packet_nil _) (packet_nil _) (by simp [tags]) (by simp [tags]) i j l

private theorem packet_tags {x y : Point 2} {p q : Stage → Site} (hne : x ≠ y)
    (hp : Tendsto (fun a => point a.2 (p a)) (cluster : Filter Stage) (𝓝 x))
    (hq : Tendsto (fun a => point a.2 (q a)) (cluster : Filter Stage) (𝓝 y))
    (o o' c : Bool) :
    Packet (cluster : Filter Stage) (fun a => (tags c [(o,p a),(o',q a)]).map atom)
      (tags c [(o,x),(o',y)]) := by
  have hx := packet_atom hp
  have hy := packet_atom hq
  have hxy := hx.append hy cluster_le (by simp [hne.symm])
  have h₀ := packet_nil (cluster : Filter Stage)
  cases o <;> cases o' <;> cases c <;> simp [tags] <;> assumption

theorem bare_pair (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b) (hr : 10 ≤ R)
    {x y : Point 2} {p q : Stage → Site}
    (hx : 0 < x 0 ∧ x 0 < 1 ∧ ‖x‖ ≤ 2) (hy : 0 < y 0 ∧ y 0 < 1 ∧ ‖y‖ ≤ 2)
    (hne : x ≠ y)
    (hp : Tendsto (fun a => point a.2 (p a)) (cluster : Filter Stage) (𝓝 x))
    (hq : Tendsto (fun a => point a.2 (q a)) (cluster : Filter Stage) (𝓝 y))
    (o o' c : Bool) (i j l : ℕ) :
    Tendsto (fun a => bare ν z Δ R a [(o,p a),(o',q a)] [(!o,p a),(!o',q a)] c i j l)
      (cluster : Filter Stage)
      (𝓝 (continuum ν z Δ R [(o,x),(o',y)] [(!o,x),(!o',y)] c i j l)) := by
  have he : (tags c [(o,x),(o',y)] ++ tags c [(!o,x),(!o',y)]).Perm [x,y] := by
    cases o <;> cases o' <;> cases c <;>
      first | exact List.Perm.refl _ | exact List.Perm.swap _ _ _
  refine bare_limit h hg hu hb hr (P := fun a => [(o,p a),(o',q a)])
    (N := fun a => [(!o,p a),(!o',q a)]) c (packet_tags hne hp hq o o' c)
    (packet_tags hne hp hq (!o) (!o') c) ?_ (he.nodup_iff.mpr (by simp [hne])) i j l
  intro w hw
  have hw' := he.mem_iff.mp hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
  rcases hw' with rfl | rfl
  · exact hx
  · exact hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal
