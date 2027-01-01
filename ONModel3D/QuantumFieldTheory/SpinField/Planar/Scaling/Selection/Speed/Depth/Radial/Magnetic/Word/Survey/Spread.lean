module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Third
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile

/-! Convert clearance of moving real insertions to disjoint
rounded survey supports with one depth-independent aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Reference Critical Finset Meet Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Return.Local
open Letter.Period.Magnetic.Short (snap)
open Seed (Stencil)
open Smooth.Grid (point point_snap_dist mesh)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g k H q D j : ℕ} {K : Channel (width m) A}
local notation "b" => (width m:ℝ)


open QFTInfra.Foundation (Point radius)

theorem snap_margin (hb : 1 < b) (j : ℕ) (x y : Point 2) :
    b^j * radius (x-y) ≤
      2 * ‖Smooth.Grid.snap (width m) j x - Smooth.Grid.snap (width m) j y‖ + 4 := by
  have h : 0 < width m := by exact_mod_cast (zero_lt_one.trans hb)
  let z := Smooth.Grid.snap (I := Fin 3) (width m) j
  let u := point (I := Fin 3) (width m) j
  have h₁ : dist x (u (z x)) ≤ (b^j)⁻¹ := by
    rw [dist_comm]
    exact point_snap_dist h j x
  have h₂ := point_snap_dist h j y
  have h₃ := dist_triangle x (u (z x)) y
  have h₄ := dist_triangle (u (z x)) (u (z y)) y
  have h₅ := distance_le (m := m) j (z x) (z y)
  have h₆ : ‖x-y‖ ≤ (‖z x-z y‖+2) / b^j := by
    rw [← dist_eq_norm]
    rw [← dist_eq_norm] at h₅
    change dist (u (z y)) y ≤ (b^j)⁻¹ at h₂
    rw [add_div,div_eq_mul_inv 2]
    linarith only [h₁,h₂,h₃,h₄,h₅]
  rw [le_div_iff₀ (pow_pos (zero_lt_one.trans hb) _)] at h₆
  refine (mul_le_mul_of_nonneg_left (Collision.Ring.radius_le_two_norm (x-y))
    (pow_pos (zero_lt_one.trans hb) j).le).trans ?_
  change b^j * (2 * ‖x-y‖) ≤ 2 * ‖z x-z y‖ + 4
  linarith only [h₆]

theorem spread (hb : 1 < b) {ε : ℝ} (hg : 16 ≤ (g:ℝ)*ε) (D : Stencil q)
    (h : D.Separate ε) (hd : ∀ i, (g:ℝ) ≤ b^j*(D.d i).val) :
    Spaced g (D.order m j) := by
  have hg₀ : 0 < (g:ℝ) := by
    by_contra! hh
    rw [le_antisymm hh (Nat.cast_nonneg _),zero_mul] at hg
    norm_num at hg
  let t := fun i => Smooth.sites (snap m j D.x) i
  intro i l hil
  have ht : (D.order m j).length = q := List.length_ofFn
  let I := Fin.cast ht i
  let J := Fin.cast ht l
  have hs := h I J (fun he => hil (Fin.ext (congrArg (fun z : Fin q => z.val) he)))
  have hget (u : Index (D.order m j)) :
      (D.order m j).get u =
        (t (Fin.cast ht u),⌊b^j*(D.d (Fin.cast ht u)).val⌋₊,D.c (Fin.cast ht u)) :=
    List.get_ofFn (fun i : Fin q => (t i,⌊b^j*(D.d i).val⌋₊,D.c i)) u
  rw [hget i,hget l]
  change 4 * ((⌊b^j*(D.d I).val⌋₊:ℝ) + (⌊b^j*(D.d J).val⌋₊:ℝ)) < g * ‖t I - t J‖
  have hp := pow_pos (zero_lt_one.trans hb) j
  have he : b^j * radius (D.x I-D.x J) ≤ 2 * ‖t I - t J‖ + 4 :=
    snap_margin hb j (D.x I) (D.x J)
  linarith only [Nat.floor_le (mul_nonneg hp.le (D.d I).property.le),
    Nat.floor_le (mul_nonneg hp.le (D.d J).property.le),hd I,hd J,
    mul_le_mul_of_nonneg_left he hg₀.le,
    mul_lt_mul_of_pos_left hs (mul_pos hg₀ hp),
    mul_le_mul_of_nonneg_right hg (mul_pos hp (add_pos (D.d I).property (D.d J).property)).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
