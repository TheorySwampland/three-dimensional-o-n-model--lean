module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair.General
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Cap

/-! The endpoint cap and the remote cap use distinct separating
planes. At each plane the unit zero transfers to the actual mirror
distance on the sampled tail. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair

open Collision QFTInfra.Foundation
open Return (Tail)
open List (replicate)
open Pole (remote remote_one)

section

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Γ : Ring.Gauge}
    {U : Tail} {d : ℕ}
    (h : SampleAt ν S z μ Γ U) (hd : Terminal.Degree (unitReading μ) d)

include h hd

theorem table_cap_at {R : ℝ} {x y : Point 2} (_hr : 10 ≤ R) (hy : 0 < y 0) (hy' : y 0 < 1)
    (i : Fin 3) (hi : i = 0 ∨ i = 1) :
    tableAt U ν z Γ R x y (replicate (d+1) i) (1 :: replicate d 0) = 0 := by
  obtain ⟨w, hw⟩ := Peak.endpoint_wall (R := R) (x := x) (d := d) hy hy' i hi
  have hz := joint_cap_on h.toSnapshot (hd.zero (d+1) (Nat.lt_succ_self _))
    hw.1 hw.2 (by simp)
  rw [List.append_nil] at hz
  rw [tableAt, Leg.ranked_local_at U _ _ _ _ _ _ _ _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    List.map_replicate, hz, mul_zero, zero_div, Complex.ofReal_zero]

theorem remote_cap_at {R : ℝ} (hr : 10 ≤ R) {X Y : List (Point 2)}
    (hs : ∀ u ∈ X ++ Y, ‖u‖ ≤ 2) (hxy : X.Disjoint Y) {m : ℕ} (hm : d < m) :
    joint U ν z X (Y ++ replicate m (remote R)) = 0 := by
  have hw : Cloud.Isolated ⟨1,3,false⟩ (remote R) Y X := by
    constructor
    · change 3 - remote R 1 < 0
      rw [remote_one]
      linarith only [hr]
    intro u hu
    change 0 < 3 - u 1
    have hu' : u ∈ X ++ Y := List.mem_append.mpr (List.mem_append.mp hu).symm
    have hh := norm_le_pi_norm u 1
    rw [Real.norm_eq_abs] at hh
    linarith only [le_abs_self (u 1), hh, hs u hu']
  have he := hw.replicate_disjoint hxy.symm m
  rw [joint_perm U ν z (List.Perm.refl X) List.perm_append_comm,
    joint_comm_on U h.toSeparatedBound he.symm]
  exact joint_cap_on h.toSnapshot (hd.zero m hm) hw.1 hw.2 hxy.symm

end

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {U : Tail} {d : ℕ}
    (h : Sample ν S z μ Δ U) (hd : Terminal.Degree (unitReading μ) d)

include h hd

theorem table_cap {R : ℝ} {x y : Point 2} (_hr : 10 ≤ R) (hy : 0 < y 0) (hy' : y 0 < 1)
    (i : Fin 3) (hi : i = 0 ∨ i = 1) :
    table U ν z Δ R x y (replicate (d+1) i) (1 :: replicate d 0) = 0 :=
  table_cap_at h.general hd _hr hy hy' i hi

theorem remote_cap {R : ℝ} (hr : 10 ≤ R) {X Y : List (Point 2)}
    (hs : ∀ u ∈ X ++ Y, ‖u‖ ≤ 2) (hxy : X.Disjoint Y) {m : ℕ} (hm : d < m) :
    joint U ν z X (Y ++ replicate m (remote R)) = 0 :=
  remote_cap_at h.general hd hr hs hxy hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair
