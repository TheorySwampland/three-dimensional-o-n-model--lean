module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Transport.Position
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A whole first-level cell has width equal to one parent site. This leaves two fine steps of rounding room without changing the parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Transport

open Critical Filter Finset Real TreeJet WordJet PowerSeries Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (extentBox Index)
open Network
open Network.Flow.Mark (Book)
open Contact (Words marks)
open Magnetic.Word.Geometry (Ready)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g j B k : ℕ}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {ρ R : Spacing} {α : ℝ} {a a' : Signal.Mark}
    {w w' : List Signal.Mark}
    {κ : Type} {F : Network.Flow.Frame κ} {b : Book κ} {t : F.Tone} {u : Words t}

open QFTInfra.Foundation (Point)

theorem centers {a c : Spacing} (ha : a.val * width m = c.val) (x : Point 2) :
    ‖Collision.cell a x-width m • Collision.cell c x‖ ≤ (width m:ℝ) := by
  have hw : 0 < (width m:ℝ) := Nat.cast_pos.mpr
    (Stress.Fixed.Construction.Mesh.Root.Block.width_pos _)
  apply (pi_norm_le_iff_of_nonneg hw.le).mpr
  intro i
  have he : x i/a.val = (width m:ℝ)*(x i/c.val) := by rw [← ha]; field_simp
  have hl : (width m:ℤ)*⌊x i/c.val⌋ ≤ ⌊x i/a.val⌋ := by
    rw [Int.le_floor,he,Int.cast_mul,Int.cast_natCast]
    exact mul_le_mul_of_nonneg_left (Int.floor_le _) hw.le
  have hu : ⌊x i/a.val⌋ < (width m:ℤ)*(⌊x i/c.val⌋+1) := by
    rw [Int.floor_lt,he,Int.cast_mul,Int.cast_natCast,Int.cast_add,Int.cast_one]
    exact mul_lt_mul_of_pos_left (Int.lt_floor_add_one _) hw
  rw [mul_add,mul_one] at hu
  simp only [Collision.cell,Pi.sub_apply,nsmul_eq_mul,Int.norm_eq_abs]
  exact_mod_cast (show |⌊x i/a.val⌋ - (width m:ℤ)*⌊x i/c.val⌋| ≤ (width m:ℤ) by
    rw [abs_le]; omega)

namespace Position

variable (h : Position K g j ρ w w')

def index : Index w ≃ Index w' := finCongr h.near.length_eq

theorem close (i : Index w) : Near (w.get i) (w'.get (h.index i)) :=
  h.near.get i.isLt (h.index i).isLt

include h in
set_option maxHeartbeats 1200000 in
theorem different (i l : Index w') (he : i ≠ l) :
    Disjoint (Exchange.Assembly.region m j ρ (w'.get i))
      (Exchange.Assembly.region m j ρ (w'.get l)) := by
  refine Set.disjoint_left.mpr fun y hy hz => ?_
  have h₁ := (h.site i).room.limit (x := y) (p := (w'.get i).1) (by simpa only [Exchange.Assembly.region,Finset.mem_coe,pow_one] using hy)
  have h₂ := (h.site l).room.limit (x := y) (p := (w'.get l).1) (by simpa only [Exchange.Assembly.region,Finset.mem_coe,pow_one] using hz)
  have h₃ := norm_sub_le_norm_sub_add_norm_sub (w'.get i).1 y (w'.get l).1
  rw [norm_sub_rev _ y] at h₃
  linarith only [h₁,h₂,h₃,h.gap i l he]

end Position

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Transport
end
