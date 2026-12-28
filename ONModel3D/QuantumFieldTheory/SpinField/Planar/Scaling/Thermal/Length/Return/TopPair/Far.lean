module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.TopPair.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Joint
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Pair

/-! The outward comparison is uniform over the complete remote column
of each length. Positive points can move or coincide in the local ball. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.TopPair

open Collision Filter QFTInfra.Foundation
open FirstZero.Orbit (Cycle unitReading)
open Pole (tip remote)
open List (replicate)
open scoped Topology

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Γ : Ring.Gauge} {q : Cycle}

theorem column_at (h : SelectedAt ν S z μ Γ q) (l : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in q.far, ∀ P : List (Point 2), P.length = l → (∀ x ∈ P, ‖x‖ ≤ 2) →
      |joint q.main ν z P (replicate l (remote R)) / Γ.radial R ^ l - unitReading μ l| < ε := by
  filter_upwards [estimate_far_at h l ((1/2:ℝ) • tip) 2 (half_pos hε),
    (eventually_ge_atTop (10:ℝ)).filter_mono q.far_le] with R he hr P hl hp
  have hd : P.Disjoint (replicate l (remote R)) := fun x hx hy =>
    Peak.ne_remote hr (hp x hx) (List.eq_of_mem_replicate hy)
  have ht := he P (replicate l (remote R)) hl List.length_replicate hp (by
    intro x hx
    rw [List.eq_of_mem_replicate hx, remote, dist_self]
    norm_num)
  have hf := pow_pos (Γ.positive (by linarith only [hr] : 0 < R)) l
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [div_sub' hf.ne', abs_div, abs_of_pos hf, div_le_iff₀ hf, mul_comm (ε/2)]
  exact ht.joint_le_on h.toSnapshot hd (mul_pos hf (half_pos hε)).le

theorem far_at (h : SelectedAt ν S z μ Γ q) {ι : Type*} {L : Filter ι} {R : ι → ℝ}
    {P : ι → List (Point 2)} {l : ℕ} (hr : Tendsto R L q.far)
    (hl : ∀ᶠ a in L, (P a).length = l) (hp : ∀ᶠ a in L, ∀ x ∈ P a, ‖x‖ ≤ 2) :
    Tendsto (fun a => joint q.main ν z (P a) (replicate l (remote (R a))) / Γ.radial (R a) ^ l)
      L (𝓝 (unitReading μ l)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hr.eventually (column_at h l hε), hl, hp] with a he ha hb
  rw [Real.dist_eq]
  exact he (P a) ha hb

theorem far_table_at (h : SelectedAt ν S z μ Γ q) {ι : Type*} {L : Filter ι} {R : ι → ℝ}
    {x y : ι → Point 2} (hr : Tendsto R L q.far) (hx : ∀ᶠ a in L, ‖x a‖ ≤ 2)
    (P : List (Fin 3)) :
    Tendsto (fun a => tableAt q.main ν z Γ (R a) (x a) (y a) P (replicate P.length 0))
      L (𝓝 (unitReading μ P.length : ℂ)) := by
  let X (a : ι) := P.map ![0,tip,x a]
  have hl : ∀ᶠ a in L, (X a).length = P.length := Eventually.of_forall fun _ => List.length_map _
  have hp : ∀ᶠ a in L, ∀ w ∈ X a, ‖w‖ ≤ 2 := by
    filter_upwards [hx] with a ha w hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    exact Peak.label_norm ha i
  exact (far_at h hr hl hp).ofReal.congr fun a =>
    (Leg.ranked_remote_at q.main ν z Γ (R a) 1 ![0,tip,x a] 0 (y a) P P.length).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.TopPair
