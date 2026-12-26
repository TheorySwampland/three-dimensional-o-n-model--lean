module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Cap

/-! A charge beyond the cap vanishes once separated by a coordinate
plane. The first coordinate separates either endpoint. The second
separates the remote cluster from all bounded labels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak

open QFTInfra.Foundation
open List (replicate)
open Pole (tip remote tip_apply remote_zero remote_one)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ R : ℝ}
  {b : ℕ → ℝ} {d : ℕ} {x y : Point 2}

private theorem endpoint_wall (hy : 0 < y 0) (hy' : y 0 < 1)
    (i : Fin 3) (hi : i = 0 ∨ i = 1) :
    ∃ w, Cloud.Isolated w (![0,tip,x] i) [] (y :: replicate d (remote R)) := by
  rcases hi with rfl | rfl
  · apply Cloud.isolated_left
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hy
    rw [List.eq_of_mem_replicate hu, remote_zero]
    exact show (0 : ℝ) < 1/2 by norm_num
  · apply Cloud.isolated_right
    intro u hu
    change u 0 < tip 0
    rw [tip_apply]
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hy'
    rw [List.eq_of_mem_replicate hu, remote_zero]
    norm_num

variable (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
  (hb : CollisionLaw μ Δ b) (hd : Terminal.Degree b d)

include h hg hb hd

theorem table_cap {R : ℝ} {x y : Point 2} (_hr : 10 ≤ R) (hy : 0 < y 0) (hy' : y 0 < 1)
    (i : Fin 3) (hi : i = 0 ∨ i = 1) :
    table ν z Δ R x y (replicate (d+1) i) (1 :: replicate d 0) = 0 := by
  obtain ⟨w, hw⟩ := endpoint_wall (R := R) (x := x) (d := d) hy hy' i hi
  have hz := Cloud.joint_cap h hg hb (hd.zero (d+1) (Nat.lt_succ_self _))
    hw.1 hw.2 (by simp)
  rw [List.append_nil] at hz
  rw [table, Pole.ranked_local _ _ _ _ _ _ _ _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    List.map_replicate, hz, mul_zero, zero_div, Complex.ofReal_zero]

theorem remote_cap {R : ℝ} (hr : 10 ≤ R) {X Y : List (Point 2)}
    (hs : ∀ u ∈ X ++ Y, ‖u‖ ≤ 2) (hxy : X.Disjoint Y) {m : ℕ} (hm : d < m) :
    Cloud.joint ν z X (Y ++ replicate m (remote R)) = 0 := by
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
  rw [Cloud.joint_perm ν z (List.Perm.refl X) List.perm_append_comm,
    Cloud.joint_comm h.toRegular hg he.symm]
  exact Cloud.joint_cap h hg hb (hd.zero m hm) hw.1 hw.2 hxy.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak
