module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Definition
import Mathlib.Tactic.FinCases

/-! The common remote limit holds for a moving list of positive
points in a bounded ball, with arbitrary repetitions. The negative
location of the local mark does not enter the remote column. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak

open Filter QFTInfra.Foundation
open Cloud (joint)
open Collision.Ring (factor factor_pos)
open Pole (axis axis_norm axis_kernel tip tip_norm remote le_remote)
open List (replicate)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {b : ℕ → ℝ}

theorem far (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hb : CollisionLaw μ Δ b) {ι : Type*} {L : Filter ι} {R : ι → ℝ}
    {P : ι → List (Point 2)} {l : ℕ} (hr : Tendsto R L atTop)
    (hl : ∀ᶠ a in L, (P a).length = l) (hp : ∀ᶠ a in L, ∀ x ∈ P a, ‖x‖ ≤ 2) :
    Tendsto (fun a => joint ν z (P a) (replicate l (remote (R a))) / factor Δ (R a) ^ l)
      L (𝓝 (b l)) := by
  have ha : axis 1 ≠ 0 := norm_pos_iff.mp ((axis_norm 1).trans_gt zero_lt_one)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hl, hp, hr.eventually (eventually_gt_atTop 2),
    hr.eventually (Cloud.estimate_far h hb l ha ((1/2 : ℝ) • tip) 2 (half_pos hε))]
    with a hk hP hR he
  have hd : (P a).Disjoint (replicate l (remote (R a))) := by
    intro x hx hy
    have hh := hP x hx
    rw [List.eq_of_mem_replicate hy] at hh
    exact hR.not_ge ((le_remote _).trans hh)
  have hn (x : Point 2) (hx : x ∈ replicate l (remote (R a))) :
      dist x ((1/2 : ℝ) • tip + R a • axis 1) ≤ 2 := by
    rw [List.eq_of_mem_replicate hx, remote, dist_self]
    exact zero_le_two
  have hu := he (P a) _ hk List.length_replicate hP hn
  rw [axis_kernel, one_pow, mul_one] at hu
  have hf := pow_pos (factor_pos Δ (zero_lt_two.trans hR)) l
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [div_sub' hf.ne', abs_div, abs_of_pos hf, div_le_iff₀ hf, mul_comm (ε/2)]
  exact hu.joint_le h hg hd (mul_pos hf (half_pos hε)).le

theorem far_table (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hb : CollisionLaw μ Δ b) {ι : Type*} {L : Filter ι} {R : ι → ℝ}
    {x y : ι → Point 2} (hr : Tendsto R L atTop) (hx : ∀ᶠ a in L, ‖x a‖ ≤ 2)
    (P : List (Fin 3)) :
    Tendsto (fun a => table ν z Δ (R a) (x a) (y a) P (replicate P.length 0))
      L (𝓝 (b P.length : ℂ)) := by
  let X (a : ι) := P.map ![0,tip,x a]
  have hl : ∀ᶠ a in L, (X a).length = P.length := Eventually.of_forall fun _ => List.length_map _
  have hp : ∀ᶠ a in L, ∀ w ∈ X a, ‖w‖ ≤ 2 := by
    filter_upwards [hx] with a ha w hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    fin_cases i <;> simp [tip_norm, ha]
  exact (far h hg hb hr hl hp).ofReal.congr fun a =>
    (Pole.ranked_remote ν z Δ (R a) 1 ![0,tip,x a] 0 (y a) P P.length).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak
