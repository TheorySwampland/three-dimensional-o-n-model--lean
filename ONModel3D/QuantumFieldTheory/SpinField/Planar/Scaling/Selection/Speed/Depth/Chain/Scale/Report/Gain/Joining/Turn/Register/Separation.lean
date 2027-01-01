module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Separation after registration rules out an interaction between
the original packets, including a change of singleton isolation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open Acceleration
open Acceleration.Register (Packet support size span region)
open scoped Classical

variable {X Y Z : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E : Finset (Finset Site)}


open Acceleration.Register (Geometry lattice contact_iff)

theorem cover (a : Mark D) (hd : X ∈ D) (hX : Connected H X) (hx : x ∈ X) (g : Geometry m H r u δ) :
    ∃ y ∈ title m a X, dist x (Block.center 0 m y) ≤ width m := by
  obtain ⟨y,hy,hz⟩ := covered a hd hX g.positive.le m hx
  have hh : δ*width m ≤ (1/10:ℝ)*width m :=
    mul_le_mul_of_nonneg_right g.thin (Nat.cast_nonneg _)
  have hb : (width m:ℝ) = 2*m+1 := by simp [width]
  exact ⟨y,hy,by linarith only [hz,g.large,div_nonneg g.radius g.step.le,hh,hb,g.broad]⟩

variable (h : Geometry m H r u δ) {a : Mark D} {b : Mark E}
include h

theorem first_contact (hD : X ∈ D) (hE : Y ∈ E) (hX : Connected H X) (hY : Connected H Y)
    (hx : x ∈ X) (hy : y ∈ Y) (he : ‖x-y‖ ≤ H*width m/3) :
    ¬(lattice H).Apart (title m a X) (title m b Y) := by
  obtain ⟨i,hi,ha⟩ := cover a hD hX hx h
  obtain ⟨j,hj,hb⟩ := cover b hE hY hy h
  have ht := dist_triangle (Block.center 0 m i) x (Block.center 0 m j)
  have hu := dist_triangle x y (Block.center 0 m j)
  rw [Block.center_dist,dist_comm _ x] at ht
  rw [dist_eq_norm x y] at hu
  refine (contact_iff h.positive.le).mpr ⟨i,hi,j,hj,?_⟩
  have hw : (0:ℝ) < width m := by exact_mod_cast width_pos m
  apply le_of_mul_le_mul_left _ hw
  linarith only [ht,hu,ha,hb,he,mul_le_mul_of_nonneg_right h.range hw.le,hw]

theorem apart (hD : Packet H D) (hE : Packet H E)
    (ha : (lattice H).Apart (output m a) (output m b))
    (hX : X ∈ D) (hY : Y ∈ E) (hx : x ∈ X) (hy : y ∈ Y) :
    H*width m/3 < ‖x-y‖ := by
  by_contra! he
  exact first_contact (a := a) (b := b) h hX hY (hD.connected _ hX) (hE.connected _ hY) hx hy he
    (ha.restrict (subset_output _ a hX) (subset_output _ b hY))

theorem distinct (hD : Packet H D) (hE : Packet H E)
    (ha : (lattice H).Apart (output m a) (output m b))
    (hX : X ∈ D) (hY : Y ∈ E) (hx : x ∈ X) (hy : y ∈ Y) :
    H < ‖x-y‖ :=
  lt_of_le_of_lt (by linarith only [mul_le_mul_of_nonneg_left h.broad h.positive.le])
    (apart h hD hE ha hX hY hx hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
