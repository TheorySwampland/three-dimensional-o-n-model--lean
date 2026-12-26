module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Highest.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Far

/-! On the selected outward return all positive locations may move
within a bounded set, including repeated entries. The local negative
weight does not occur in the remote column. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

open Collision Filter QFTInfra.Foundation
open Collision.Ring (factor)
open Pole (axis tip remote le_remote)
open List (replicate)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {Γ : Ring.Gauge}
    {q : Cycle}
    {ι : Type*} {L : Filter ι} {R : ι → ℝ}

theorem remote_column_at (h : SelectedAt ν S z μ Γ q)
    {P : ι → List (Point 2)} {l : ℕ} {B : ℝ} (hr : Tendsto R L q.far)
    (hl : ∀ᶠ a in L, (P a).length = l) (hp : ∀ᶠ a in L, ∀ x ∈ P a, ‖x‖ ≤ B) :
    Tendsto (fun a => joint q.main ν z (P a) (replicate l (remote (R a))) / Γ.radial (R a) ^ l)
      L (𝓝 (unitReading μ l)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hl, hp, (hr.mono_right q.far_le).eventually (eventually_gt_atTop (max B 0)),
    hr.eventually (estimate_far_at h l ((1/2 : ℝ) • tip) (max B 0) (half_pos hε))]
    with a hk hP hR he
  have hd : (P a).Disjoint (replicate l (remote (R a))) := by
    intro x hx hy
    have hh := (hP x hx).trans (le_max_left B 0)
    rw [List.eq_of_mem_replicate hy] at hh
    exact hR.not_ge ((le_remote _).trans hh)
  have hn (x : Point 2) (hx : x ∈ replicate l (remote (R a))) :
      dist x ((1/2 : ℝ) • tip + R a • axis 1) ≤ max B 0 := by
    rw [List.eq_of_mem_replicate hx, remote, dist_self]
    exact le_max_right _ _
  have hu := he (P a) _ hk List.length_replicate
    (fun x hx => (hP x hx).trans (le_max_left _ _)) hn
  have hf := pow_pos (Γ.positive ((le_max_right B 0).trans_lt hR)) l
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [div_sub' hf.ne', abs_div, abs_of_pos hf, div_le_iff₀ hf, mul_comm (ε/2)]
  exact hu.joint_le_on h.toSnapshot hd (mul_pos hf (half_pos hε)).le

theorem tendsto_ranked_remote_at {I : Type} [DecidableEq I] (h : SelectedAt ν S z μ Γ q)
    (x : I → Point 2) (p : I) (P : List I) {t : ι → ℝ} {v : ι → Point 2}
    (hr : Tendsto R L q.far) :
    Tendsto (fun a => rankedAt q.main ν z Γ (R a) (t a) x p (v a) P (replicate P.length p))
      L (𝓝 (unitReading μ P.length : ℂ)) := by
  obtain ⟨B,hB⟩ := ((P.map x).finite_toSet.image (fun y => ‖y‖)).bddAbove
  have ht := remote_column_at h (P := fun _ => P.map x) (B := B) hr
    (Eventually.of_forall fun _ => List.length_map _)
    (Eventually.of_forall fun _ _ hy => hB (Set.mem_image_of_mem _ hy))
  exact ht.ofReal.congr fun a =>
    (ranked_remote_at q.main ν z Γ (R a) (t a) x p (v a) P P.length).symm

theorem remote_column (h : Selected ν S z μ Δ q)
    {P : ι → List (Point 2)} {l : ℕ} {B : ℝ} (hr : Tendsto R L q.far)
    (hl : ∀ᶠ a in L, (P a).length = l) (hp : ∀ᶠ a in L, ∀ x ∈ P a, ‖x‖ ≤ B) :
    Tendsto (fun a => joint q.main ν z (P a) (replicate l (remote (R a))) / factor Δ (R a) ^ l)
      L (𝓝 (unitReading μ l)) :=
  remote_column_at h.general hr hl hp

theorem tendsto_ranked_remote {I : Type} [DecidableEq I] (h : Selected ν S z μ Δ q)
    (x : I → Point 2) (p : I) (P : List I) {t : ι → ℝ} {v : ι → Point 2}
    (hr : Tendsto R L q.far) :
    Tendsto (fun a => ranked q.main ν z Δ (R a) (t a) x p (v a) P (replicate P.length p))
      L (𝓝 (unitReading μ P.length : ℂ)) :=
  tendsto_ranked_remote_at h.general x p P (t := t) (v := v) hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
