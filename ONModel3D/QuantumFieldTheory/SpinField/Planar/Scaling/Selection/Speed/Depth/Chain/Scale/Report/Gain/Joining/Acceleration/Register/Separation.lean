module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Occupied
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! All first-stage neighbors are joined in the second stage.
Consequently isolation can be tested within a single connected
parent group. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register

open Finset
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open scoped Classical

variable {X Y Z : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E : Finset (Finset Site)}

variable (h : Geometry m H r u δ)

theorem Geometry.cover (hX : Connected H X) (hx : x ∈ X) (g : Geometry m H r u δ) :
    ∃ y ∈ title m X, dist x (Block.center 0 m y) ≤ width m := by
  obtain ⟨y,hy,hz⟩ := covered hX g.positive.le m hx
  have hh : δ*width m ≤ (1/10:ℝ)*width m :=
    mul_le_mul_of_nonneg_right g.thin (Nat.cast_nonneg _)
  have hb : (width m:ℝ) = 2*m+1 := by simp [width]
  exact ⟨y,hy,by linarith only [hz,g.large,div_nonneg g.radius g.step.le,hh,hb,g.broad]⟩

include h

theorem first_contact (hX : Connected H X) (hY : Connected H Y)
    (hx : x ∈ X) (hy : y ∈ Y) (he : ‖x-y‖ ≤ H*width m/3) :
    ¬(lattice H).Apart (title m X) (title m Y) := by
  obtain ⟨i,hi,ha⟩ := h.cover hX hx
  obtain ⟨j,hj,hb⟩ := h.cover hY hy
  have ht := dist_triangle (Block.center 0 m i) x (Block.center 0 m j)
  have hu := dist_triangle x y (Block.center 0 m j)
  rw [Block.center_dist,dist_comm _ x] at ht
  rw [dist_eq_norm x y] at hu
  refine (contact_iff h.positive.le).mpr ⟨i,hi,j,hj,?_⟩
  have hw : (0:ℝ) < width m := by exact_mod_cast width_pos m
  apply le_of_mul_le_mul_left _ hw
  linarith only [ht,hu,ha,hb,he,mul_le_mul_of_nonneg_right h.range hw.le,hw]

theorem apart (hD : Packet H D) (hE : Packet H E)
    (ha : (lattice H).Apart (output m D) (output m E))
    (hX : X ∈ D) (hY : Y ∈ E) (hx : x ∈ X) (hy : y ∈ Y) :
    H*width m/3 < ‖x-y‖ := by
  by_contra! he
  exact first_contact h (hD.connected _ hX) (hE.connected _ hY) hx hy he
    (ha.restrict (subset_output _ hX) (subset_output _ hY))

theorem distinct (hD : Packet H D) (hE : Packet H E)
    (ha : (lattice H).Apart (output m D) (output m E))
    (hX : X ∈ D) (hY : Y ∈ E) (hx : x ∈ X) (hy : y ∈ Y) :
    H < ‖x-y‖ :=
  lt_of_le_of_lt (by linarith only [mul_le_mul_of_nonneg_left h.broad h.positive.le])
    (apart h hD hE ha hX hY hx hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register
end
