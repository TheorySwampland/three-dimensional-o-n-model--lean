module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output.General
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair.Slab
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Slab.Ends

/-! In a given replica each marked site appears once. The two endpoint
packets and the remote packet use the selected sample for every
assignment of the marks. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open Collision.Signal (bare bareAt)
open Cloud (Stage spot atom smooth_spot Packet packet_atom packet_nil)
open Pole (tip remote)
open Replica (tags)
open Replica.Free (Dose Legs)
open NonGaussian.Harmonic.Spatial (point)
open List (replicate)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {Δ R : ℝ} {U : Tail}

private theorem prepend {P : Stage → List Dose} {X : List (Point 2)}
    (hp : Packet (stage U : Filter Stage) P X) (x : Point 2) (i : ℕ) :
    Packet (stage U : Filter Stage) (fun a => replicate i (spot x a) ++ P a)
      (replicate i x ++ X) := by
  induction i with
  | zero => exact hp
  | succ i ih =>
    simpa only [List.replicate_succ, List.cons_append] using
      ((smooth_spot x).mono (cluster_le U)).cons ih

private theorem bare_limit_at (h : SampleAt ν S z μ Γ U) (hr : 10 ≤ R)
    {P N : Stage → Legs} {X Y : List (Bool × Point 2)} (c : Bool)
    (hp : Packet (stage U : Filter Stage) (fun a => (tags c (P a)).map atom) (tags c X))
    (hn : Packet (stage U : Filter Stage) (fun a => (tags c (N a)).map atom) (tags c Y))
    (hs : ∀ x ∈ tags c X ++ tags c Y, 0 < x 0 ∧ x 0 < 1 ∧ ‖x‖ ≤ 2)
    (hd : (tags c X ++ tags c Y).Nodup) (i j l : ℕ) :
    Tendsto (fun a => bareAt ν z Γ R a (P a) (N a) c i j l) (stage U : Filter Stage)
      (𝓝 (continuumAt U ν z Γ R X Y c i j l)) := by
  have hp' := prepend (prepend hp tip j) 0 i
  have hn' := (prepend hn.reverse (remote R) l).reverse
  simp only [List.reverse_append, List.reverse_reverse, List.reverse_replicate] at hn'
  have ht := TopPair.resolved_at h hr hs hd i j l
  have he := Peak.slab_disjoint hr hs hd i j l
  rw [List.append_assoc] at ht he
  have hl := Readout.tendsto_on ht h.toSnapshot hp' hn' (stage_le U) he
  simp only [bareAt, continuumAt, List.append_assoc]
  exact hl.div_const _

theorem bare_empty_at (h : SampleAt ν S z μ Γ U) (hr : 10 ≤ R)
    (c : Bool) (i j l : ℕ) :
    Tendsto (fun a => bareAt ν z Γ R a [] [] c i j l) (stage U : Filter Stage)
      (𝓝 (continuumAt U ν z Γ R [] [] c i j l)) := by
  exact bare_limit_at h hr (P := fun _ => []) (N := fun _ => []) (X := []) (Y := [])
    c (packet_nil _) (packet_nil _) (by simp [tags]) (by simp [tags]) i j l

private theorem packet_tags {x y : Point 2} {p q : Stage → Site} (hne : x ≠ y)
    (hp : Tendsto (fun a => point a.2 (p a)) (stage U : Filter Stage) (𝓝 x))
    (hq : Tendsto (fun a => point a.2 (q a)) (stage U : Filter Stage) (𝓝 y))
    (o o' c : Bool) :
    Packet (stage U : Filter Stage) (fun a => (tags c [(o,p a),(o',q a)]).map atom)
      (tags c [(o,x),(o',y)]) := by
  have hx := packet_atom hp
  have hy := packet_atom hq
  have hxy := hx.append hy (cluster_le U) (by simp [hne.symm])
  have h₀ := packet_nil (stage U : Filter Stage)
  cases o <;> cases o' <;> cases c <;> simp [tags] <;> assumption

theorem bare_pair_at (h : SampleAt ν S z μ Γ U) (hr : 10 ≤ R)
    {x y : Point 2} {p q : Stage → Site}
    (hx : 0 < x 0 ∧ x 0 < 1 ∧ ‖x‖ ≤ 2) (hy : 0 < y 0 ∧ y 0 < 1 ∧ ‖y‖ ≤ 2)
    (hne : x ≠ y)
    (hp : Tendsto (fun a => point a.2 (p a)) (stage U : Filter Stage) (𝓝 x))
    (hq : Tendsto (fun a => point a.2 (q a)) (stage U : Filter Stage) (𝓝 y))
    (o o' c : Bool) (i j l : ℕ) :
    Tendsto (fun a => bareAt ν z Γ R a [(o,p a),(o',q a)] [(!o,p a),(!o',q a)] c i j l)
      (stage U : Filter Stage)
      (𝓝 (continuumAt U ν z Γ R [(o,x),(o',y)] [(!o,x),(!o',y)] c i j l)) := by
  have he : (tags c [(o,x),(o',y)] ++ tags c [(!o,x),(!o',y)]).Perm [x,y] := by
    cases o <;> cases o' <;> cases c <;>
      first | exact List.Perm.refl _ | exact List.Perm.swap _ _ _
  refine bare_limit_at h hr (P := fun a => [(o,p a),(o',q a)])
    (N := fun a => [(!o,p a),(!o',q a)]) c (packet_tags hne hp hq o o' c)
    (packet_tags hne hp hq (!o) (!o') c) ?_ (he.nodup_iff.mpr (by simp [hne])) i j l
  intro w hw
  have hw' := he.mem_iff.mp hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
  rcases hw' with rfl | rfl
  · exact hx
  · exact hy

theorem bare_empty (h : Sample ν S z μ Δ U) (hr : 10 ≤ R)
    (c : Bool) (i j l : ℕ) :
    Tendsto (fun a => bare ν z Δ R a [] [] c i j l) (stage U : Filter Stage)
      (𝓝 (continuum U ν z Δ R [] [] c i j l)) :=
  bare_empty_at h.general hr c i j l

theorem bare_pair (h : Sample ν S z μ Δ U) (hr : 10 ≤ R)
    {x y : Point 2} {p q : Stage → Site}
    (hx : 0 < x 0 ∧ x 0 < 1 ∧ ‖x‖ ≤ 2) (hy : 0 < y 0 ∧ y 0 < 1 ∧ ‖y‖ ≤ 2)
    (hne : x ≠ y)
    (hp : Tendsto (fun a => point a.2 (p a)) (stage U : Filter Stage) (𝓝 x))
    (hq : Tendsto (fun a => point a.2 (q a)) (stage U : Filter Stage) (𝓝 y))
    (o o' c : Bool) (i j l : ℕ) :
    Tendsto (fun a => bare ν z Δ R a [(o,p a),(o',q a)] [(!o,p a),(!o',q a)] c i j l)
      (stage U : Filter Stage)
      (𝓝 (continuum U ν z Δ R [(o,x),(o',y)] [(!o,x),(!o',y)] c i j l)) :=
  bare_pair_at h.general hr hx hy hne hp hq o o' c i j l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output
