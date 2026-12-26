module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Highest.Ranked
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Pair

/-! The common remote limit holds for a moving list of positive
points in a bounded ball, with arbitrary repetitions. The negative
location of the local mark does not enter the remote column. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair

open Collision Filter QFTInfra.Foundation
open Collision.Ring (factor)
open Pole (tip remote)
open List (replicate)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Γ : Ring.Gauge} {Δ : ℝ} {q : Cycle}

theorem far_at (h : SelectedAt ν S z μ Γ q) {ι : Type*} {L : Filter ι} {R : ι → ℝ}
    {P : ι → List (Point 2)} {l : ℕ} (hr : Tendsto R L q.far)
    (hl : ∀ᶠ a in L, (P a).length = l) (hp : ∀ᶠ a in L, ∀ x ∈ P a, ‖x‖ ≤ 2) :
    Tendsto (fun a => joint q.main ν z (P a) (replicate l (remote (R a))) / Γ.radial (R a) ^ l)
      L (𝓝 (unitReading μ l)) :=
  Leg.remote_column_at h hr hl hp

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

theorem far (h : Selected ν S z μ Δ q) {ι : Type*} {L : Filter ι} {R : ι → ℝ}
    {P : ι → List (Point 2)} {l : ℕ} (hr : Tendsto R L q.far)
    (hl : ∀ᶠ a in L, (P a).length = l) (hp : ∀ᶠ a in L, ∀ x ∈ P a, ‖x‖ ≤ 2) :
    Tendsto (fun a => joint q.main ν z (P a) (replicate l (remote (R a))) / factor Δ (R a) ^ l)
      L (𝓝 (unitReading μ l)) :=
  far_at h.general hr hl hp

theorem far_table (h : Selected ν S z μ Δ q) {ι : Type*} {L : Filter ι} {R : ι → ℝ}
    {x y : ι → Point 2} (hr : Tendsto R L q.far) (hx : ∀ᶠ a in L, ‖x a‖ ≤ 2)
    (P : List (Fin 3)) :
    Tendsto (fun a => table q.main ν z Δ (R a) (x a) (y a) P (replicate P.length 0))
      L (𝓝 (unitReading μ P.length : ℂ)) :=
  far_table_at h.general (y := y) hr hx P

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair
